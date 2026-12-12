-- Prove2me | solution 2 for ShapiroKaramataAczelVascGeometry.popoviciu_incremental_amgm_n3_sos
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T22:06:33.844996+00:00
-- url     : https://prove2.me/submissions/a806198b-0429-406d-bdfc-980b1a714eca

import Definitions.hex_10.hex_59.Def_ShapiroKaramataAczelVascGeometry_9QFTM1
import Theorems.hex_15.hex_ec.Thm_ShapiroKaramataAczelVascGeometry_sq_eq_zero_int
import Theorems.hex_bd.hex_83.Thm_ShapiroKaramataAczelVascGeometry_sq_nonneg_int

open ShapiroKaramataAczelVascGeometry

theorem solution (a b c : Int) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    4 * (a + b + c) ^ 3 - 27 * (a + b) ^ 2 * c = (a + b - 2 * c) ^ 2 * (4 * a + 4 * b + c) ∧
    27 * (a + b) ^ 2 * c ≤ 4 * (a + b + c) ^ 3 ∧
    (4 * (a + b + c) ^ 3 = 27 * (a + b) ^ 2 * c ↔ a + b = 2 * c) := by
  have hid : 4 * (a + b + c) ^ 3 - 27 * (a + b) ^ 2 * c = (a + b - 2 * c) ^ 2 * (4 * a + 4 * b + c) := by grind
  have hfac : 0 < 4 * a + 4 * b + c := by omega
  have hnn := Int.mul_nonneg (sq_nonneg_int (a + b - 2 * c)) (by omega : 0 ≤ 4 * a + 4 * b + c)
  refine ⟨hid, by omega, ?_⟩
  constructor
  · intro heq
    have hsq0 : (a + b - 2 * c) ^ 2 = 0 := by
      by_cases h0 : (a + b - 2 * c) ^ 2 = 0
      · exact h0
      · have hp : 0 < (a + b - 2 * c) ^ 2 := by have := sq_nonneg_int (a + b - 2 * c); omega
        have := Int.mul_pos hp hfac; omega
    have e := sq_eq_zero_int hsq0; omega
  · intro heq
    have hz : a + b - 2 * c = 0 := by omega
    rw [hz] at hid; grind
