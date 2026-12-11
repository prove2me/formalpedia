-- Prove2me | solution 1 for UnitaryMultFiniteFree.thm19_Un_rank2_kernel_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T09:15:38.04798+00:00
-- url     : https://prove2.me/submissions/e800710b-7868-4859-bebf-7d4ef4d8a474


theorem solution (n w1 w2 : Int) (hn : 3 ≤ n) :
    0 ≤ (n - 2) * (w1 * w1) + n * (w2 * w2) := by
  have sq : ∀ a : Int, 0 ≤ a * a := by
    intro a
    rcases Int.le_total 0 a with h | h
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -a := by omega
      have := Int.mul_nonneg h' h'
      rw [Int.neg_mul_neg] at this
      exact this
  have h1 := Int.mul_nonneg (show (0:Int) ≤ n - 2 by omega) (sq w1)
  have h2 := Int.mul_nonneg (show (0:Int) ≤ n by omega) (sq w2)
  omega
