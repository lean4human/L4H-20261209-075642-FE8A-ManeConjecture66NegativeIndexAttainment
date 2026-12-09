-- trureturing-ref: 837f9c718ae0607cf45876459311ba4677717d22
import Target
import D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation

open Polynomial
open D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation (a F zeta)

private theorem maneBackwardPolynomial_eq (k m : ℕ) :
    maneBackwardPolynomial k m = a k m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    conv_lhs => rw [maneBackwardPolynomial]
    conv_rhs => rw [a]
    by_cases hm : m = 0
    · simp only [hm, if_true]
    by_cases hk : k = 0 ∨ m < k
    · simp only [hm, hk, if_false, if_true]
    have hk_pos : 0 < k := Nat.pos_of_ne_zero (fun h => hk (Or.inl h))
    have hkm : k ≤ m := Nat.le_of_not_gt (fun h => hk (Or.inr h))
    have hsum :
        (∑ j : Fin (k - 1), X ^ (k - (j.val + 1)) *
          maneBackwardPolynomial k (m - k + (j.val + 1))) =
        (∑ j : Fin (k - 1), X ^ (k - (j.val + 1)) *
          a k (m - k + (j.val + 1))) := by
      refine Finset.sum_congr rfl ?_
      intro j _
      have hj := Fin.isLt j
      exact congrArg (fun p : Polynomial ℤ => X ^ (k - (j.val + 1)) * p)
        (ih (m - k + (j.val + 1)) (by omega))
    simpa only [hm, hk, if_false] using
      congrArg₂ (fun x y : Polynomial ℤ => x - y) (ih (m - k) (by omega)) hsum

theorem wishpool_disproof : ¬ wishpool_target_prop := by
  intro h
  apply D5.S3.Zeros.NegativeIndexTribonacciAttainmentRefutation.result
  intro k hk s hs
  simpa only [maneRootAmplitude, manePolynomial, maneBackwardPolynomial_eq, F, zeta]
    using h k hk s hs
