-- Prove2me | solution 1 for ShapiroKaramataAczelVascGeometry.motzkin_hilbert17_three_square_multiplier_sos
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-12T15:20:21.373346+00:00
-- url     : https://prove2.me/submissions/26c0ad54-b549-4ae7-a458-12fdafdd03cf

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1

open ShapiroKaramataAczelVascGeometry
theorem solution (x y : Int) :
    let M := x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1;
    (x ^ 2 + y ^ 2) * M = x ^ 2 * y ^ 2 * (x ^ 2 + y ^ 2 - 2) ^ 2 + (x ^ 2 * y - y) ^ 2 + (x * y ^ 2 - x) ^ 2 ∧
    0 ≤ M ∧
    (M = 0 ↔ x ^ 2 = 1 ∧ y ^ 2 = 1) := by
  have sq : ∀ t : Int, 0 ≤ t ^ 2 := by
    intro t
    have e : t ^ 2 = t * t := by grind
    rw [e]
    rcases Int.le_total 0 t with h | h
    · exact Int.mul_nonneg h h
    · exact Int.mul_nonneg_of_nonpos_of_nonpos h h
  have sqz : ∀ t : Int, t ^ 2 = 0 → t = 0 := by
    intro t h
    have e : t * t = 0 := by grind
    rcases Int.mul_eq_zero.mp e with h | h <;> exact h
  have pz : ∀ p t : Int, 0 < p → p * t ^ 2 = 0 → t = 0 := by
    intro p t hp h
    rcases Int.mul_eq_zero.mp h with h | h
    · omega
    · exact sqz t h
  intro M
  simp only [M]
  have i1 : (x ^ 2 + y ^ 2) * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1) = x ^ 2 * y ^ 2 * (x ^ 2 + y ^ 2 - 2) ^ 2 + (x ^ 2 * y - y) ^ 2 + (x * y ^ 2 - x) ^ 2 := by grind
  have s1 := Int.mul_nonneg (Int.mul_nonneg (sq x) (sq y)) (sq (x ^ 2 + y ^ 2 - 2))
  have s2 := sq (x ^ 2 * y - y)
  have s3 := sq (x * y ^ 2 - x)
  have hM : 0 ≤ x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1 := by
    rcases Int.lt_or_eq_of_le (Int.add_nonneg (sq x) (sq y)) with hp | hz
    · rcases Int.lt_or_le (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1) 0 with hn | hn
      · have := Int.mul_neg_of_pos_of_neg hp hn
        omega
      · exact hn
    · have hx : x ^ 2 = 0 := by have := sq x; have := sq y; omega
      have hy : y ^ 2 = 0 := by have := sq x; have := sq y; omega
      have := sqz x hx
      have := sqz y hy
      subst x; subst y; decide
  refine ⟨i1, hM, fun h => ?_, fun ⟨h1, h2⟩ => ?_⟩
  · have h0 : (x ^ 2 + y ^ 2) * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1) = 0 := by rw [h]; exact Int.mul_zero _
    have w2 := sqz _ (by omega : (x ^ 2 * y - y) ^ 2 = 0)
    have w3 := sqz _ (by omega : (x * y ^ 2 - x) ^ 2 = 0)
    have f2 : y * (x ^ 2 - 1) = 0 := by grind
    have f3 : x * (y ^ 2 - 1) = 0 := by grind
    rcases Int.mul_eq_zero.mp f2 with hy | hx2
    · subst hy; grind
    rcases Int.mul_eq_zero.mp f3 with hx | hy2
    · subst hx; grind
    exact ⟨by omega, by omega⟩
  · grind
