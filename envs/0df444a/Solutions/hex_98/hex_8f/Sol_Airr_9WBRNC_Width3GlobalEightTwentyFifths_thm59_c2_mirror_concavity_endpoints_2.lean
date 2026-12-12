-- Prove2me | solution 2 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm59_c2_mirror_concavity_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:23:37.311706+00:00
-- url     : https://prove2.me/submissions/3828d4a9-5421-4544-8b6a-a74eca20f762

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC
import Theorems.hex_5d.hex_0a.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_concave_quad_identity

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution
    (A M a a_lo a_hi R : Int)
    (ha1 : a_lo ≤ a) (ha2 : a ≤ a_hi)
    (hg : (5 * A + 8 * a) * (M - a) ≤ R) :
    (5 * A + 8 * a_lo) * (M - a_lo) ≤ R ∨ (5 * A + 8 * a_hi) * (M - a_hi) ≤ R := by
  by_cases h1 : (5 * A + 8 * a_lo) * (M - a_lo) ≤ R
  · exact Or.inl h1
  · by_cases h2 : (5 * A + 8 * a_hi) * (M - a_hi) ≤ R
    · exact Or.inr h2
    · exfalso
      have hgt1 : R < (5 * A + 8 * a_lo) * (M - a_lo) := by omega
      have hgt2 : R < (5 * A + 8 * a_hi) * (M - a_hi) := by omega
      have hid := concave_quad_identity (5 * A) M a a_lo a_hi
      by_cases heq : a_lo = a_hi
      · have haeq : a = a_lo := by omega
        subst haeq; omega
      · have hLHS : (a_hi - a_lo) * ((5 * A + 8 * a) * (M - a)) ≤ (a_hi - a_lo) * R :=
          Int.mul_le_mul_of_nonneg_left hg (by omega)
        have hA : (a_hi - a) * R ≤ (a_hi - a) * ((5 * A + 8 * a_lo) * (M - a_lo)) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        have hB : (a - a_lo) * R ≤ (a - a_lo) * ((5 * A + 8 * a_hi) * (M - a_hi)) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        have hstrict : (a_hi - a_lo) * R
            < (a_hi - a) * ((5 * A + 8 * a_lo) * (M - a_lo))
            + (a - a_lo) * ((5 * A + 8 * a_hi) * (M - a_hi)) := by
          have hsumR : (a_hi - a_lo) * R = (a_hi - a) * R + (a - a_lo) * R := by
            rw [← Int.add_mul]; congr 1; omega
          by_cases hleft : a < a_hi
          · have hAs : (a_hi - a) * R < (a_hi - a) * ((5 * A + 8 * a_lo) * (M - a_lo)) :=
              Int.mul_lt_mul_of_pos_left hgt1 (by omega)
            omega
          · have hright : a_lo < a := by omega
            have hBs : (a - a_lo) * R < (a - a_lo) * ((5 * A + 8 * a_hi) * (M - a_hi)) :=
              Int.mul_lt_mul_of_pos_left hgt2 (by omega)
            omega
        have hex : 0 ≤ 8 * ((a_hi - a) * (a - a_lo) * (a_hi - a_lo)) :=
          Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega))
        omega
