-- Prove2me | solution 1 for UnitaryMultFiniteFree.thm17_U4_rank2_psd
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-11T09:15:40.039179+00:00
-- url     : https://prove2.me/submissions/fa39ac69-ea4a-45f4-ab24-cb02509945f4


theorem solution (x y z : Int) :
    0 ≤ 6 * (x * x) + y * y + 6 * (z * z) - 4 * (x * y) - 4 * (y * z) + 4 * (x * z) := by
  have sq : ∀ a : Int, 0 ≤ a * a := by
    intro a
    rcases Int.le_total 0 a with h | h
    · exact Int.mul_nonneg h h
    · have h' : 0 ≤ -a := by omega
      have := Int.mul_nonneg h' h'
      rw [Int.neg_mul_neg] at this
      exact this
  have := sq (y - 2 * x - 2 * z); have := sq (x - z)
  grind
