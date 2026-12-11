-- Prove2me | solution 1 for UnitaryMultFiniteFree.thm15_U3_psd
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T09:15:27.603332+00:00
-- url     : https://prove2.me/submissions/e379d240-dc54-4ad5-a481-1f0f961cce22


theorem solution (x y : Int) :
    0 ≤ 2 * (x * x) - 2 * (x * y) + 2 * (y * y) := by
  have sq : ∀ a : Int, 0 ≤ a * a := by
    intro a
    rcases Int.le_total 0 a with h | h
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -a := by omega
      have := Int.mul_nonneg h' h'
      rw [Int.neg_mul_neg] at this
      exact this
  have := sq (x - y); have := sq x; have := sq y
  grind
