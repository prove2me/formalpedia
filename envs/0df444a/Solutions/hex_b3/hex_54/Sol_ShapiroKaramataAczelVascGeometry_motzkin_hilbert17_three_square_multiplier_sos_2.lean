-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.motzkin_hilbert17_three_square_multiplier_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:07:56.985397+00:00
-- url     : https://prove2.me/submissions/cc86df84-8082-4045-a4b7-9c4f9569b4ce

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1
import Theorems.hex_15.hex_ec.Thm_ShapiroKaramataAczelVascGeometry_sq_eq_zero_int
import Theorems.hex_bd.hex_83.Thm_ShapiroKaramataAczelVascGeometry_sq_nonneg_int

open ShapiroKaramataAczelVascGeometry

theorem solution (x y : Int) :
    let M := x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1;
    (x ^ 2 + y ^ 2) * M = x ^ 2 * y ^ 2 * (x ^ 2 + y ^ 2 - 2) ^ 2 + (x ^ 2 * y - y) ^ 2 + (x * y ^ 2 - x) ^ 2 ∧
    0 ≤ M ∧
    (M = 0 ↔ x ^ 2 = 1 ∧ y ^ 2 = 1) := by
  dsimp only
  have hid : (x ^ 2 + y ^ 2) * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1)
      = x ^ 2 * y ^ 2 * (x ^ 2 + y ^ 2 - 2) ^ 2 + (x ^ 2 * y - y) ^ 2 + (x * y ^ 2 - x) ^ 2 := by grind
  have hx2 := sq_nonneg_int x
  have hy2 := sq_nonneg_int y
  have hs1 : 0 ≤ x ^ 2 * y ^ 2 * (x ^ 2 + y ^ 2 - 2) ^ 2 :=
    Int.mul_nonneg (Int.mul_nonneg hx2 hy2) (sq_nonneg_int _)
  have hs2 := sq_nonneg_int (x ^ 2 * y - y)
  have hs3 := sq_nonneg_int (x * y ^ 2 - x)
  have hM_nn : 0 ≤ x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1 := by
    by_cases hxy0 : x ^ 2 + y ^ 2 = 0
    · have ex := sq_eq_zero_int (by omega : x ^ 2 = 0)
      have ey := sq_eq_zero_int (by omega : y ^ 2 = 0)
      subst ex; subst ey; omega
    · have hpos : 0 < x ^ 2 + y ^ 2 := by omega
      by_cases hge : 0 ≤ x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1
      · exact hge
      · have hlt : 0 < -(x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1) := by omega
        have hmul := Int.mul_pos hpos hlt
        have hflip : (x ^ 2 + y ^ 2) * (-(x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1))
            = -((x ^ 2 + y ^ 2) * (x ^ 4 * y ^ 2 + x ^ 2 * y ^ 4 - 3 * x ^ 2 * y ^ 2 + 1)) := by grind
        omega
  refine ⟨hid, hM_nn, ?_⟩
  constructor
  · intro hM0
    have hsum0 : x ^ 2 * y ^ 2 * (x ^ 2 + y ^ 2 - 2) ^ 2 + (x ^ 2 * y - y) ^ 2 + (x * y ^ 2 - x) ^ 2 = 0 := by
      rw [← hid, hM0]; omega
    have e2 := sq_eq_zero_int (by omega : (x ^ 2 * y - y) ^ 2 = 0)
    have e3 := sq_eq_zero_int (by omega : (x * y ^ 2 - x) ^ 2 = 0)
    have hx_ne : x ≠ 0 := by
      intro hx0; subst hx0; simp at hM0
    have hy_ne : y ≠ 0 := by
      intro hy0; subst hy0; simp at hM0
    have hf2 : (x ^ 2 - 1) * y = 0 := by grind
    have hf3 : (y ^ 2 - 1) * x = 0 := by grind
    have hx1 : x ^ 2 - 1 = 0 := by
      by_cases h : x ^ 2 - 1 = 0
      · exact h
      · exact absurd hf2 (Int.mul_ne_zero h hy_ne)
    have hy1 : y ^ 2 - 1 = 0 := by
      by_cases h : y ^ 2 - 1 = 0
      · exact h
      · exact absurd hf3 (Int.mul_ne_zero h hx_ne)
    omega
  · rintro ⟨hx1, hy1⟩
    have h4x : x ^ 4 = (x ^ 2) ^ 2 := by grind
    have h4y : y ^ 4 = (y ^ 2) ^ 2 := by grind
    rw [h4x, h4y, hx1, hy1]; decide
