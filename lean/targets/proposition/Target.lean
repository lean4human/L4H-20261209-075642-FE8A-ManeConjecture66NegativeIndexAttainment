import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Polynomial.CauchyBound

/-!
The recurrence and amplitude definitions are adapted from TrureTuring (Apache-2.0),
revision 837f9c718ae0607cf45876459311ba4677717d22,
D5/S3/Zeros/NegativeIndexTribonacciAttainmentRefutation.lean.
-/

open Polynomial

/-- The backward recurrence (1.3), with the source index written as `1 - m`. -/
noncomputable def maneBackwardPolynomial (k m : ℕ) : Polynomial ℤ :=
  if m = 0 then 1
  else if k = 0 ∨ m < k then 0
  else maneBackwardPolynomial k (m - k) -
    ∑ j : Fin (k - 1), X ^ (k - (j.val + 1)) *
      maneBackwardPolynomial k (m - k + (j.val + 1))
termination_by m
decreasing_by
  · omega
  · have hj := Fin.isLt j
    omega

/-- The source polynomial at indices `n ≤ 1`. -/
noncomputable def manePolynomial (k : ℕ) (n : ℤ) : Polynomial ℤ :=
  maneBackwardPolynomial k (1 - n).toNat

/-- The maximum of the nonzero complex root amplitudes.
For `k ≥ 2`, the real supremum is zero both for the empty set and for the
unbounded amplitude set of the zero polynomial. -/
noncomputable def maneRootAmplitude (k : ℕ) (p : Polynomial ℤ) : ℝ :=
  sSup ((fun z : ℂ => ‖z‖ ^ k) ''
    {z | z ≠ 0 ∧ (p.map (Int.castRingHom ℂ)).eval z = 0})

/-- Mane, arXiv:2507.11596v4, §6, Conjecture 6.6, attainment clause. -/
def wishpool_target_prop : Prop :=
  ∀ k : ℕ, k ≥ 3 → ∀ s : ℕ, s ≥ 1 →
    maneRootAmplitude k (manePolynomial k (-((s * k : ℕ) : ℤ))) = (s : ℝ)
