-- Prove2me | solution 2 for Airr_9WBRNC.Width3GlobalEightTwentyFifths.thm58_a2_conservation_and_concavity_endpoints
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T21:23:20.894611+00:00
-- url     : https://prove2.me/submissions/511ecb55-8b7b-421b-80fc-6bee936439cd

import Definitions.hex_13.hex_25.Def_Width3GlobalEightTwentyFifths_9WBRNC
import Theorems.hex_5d.hex_0a.Thm_Airr_9WBRNC_Width3GlobalEightTwentyFifths_concave_quad_identity

open Airr_9WBRNC.Width3GlobalEightTwentyFifths Airr_9WBRNC.Width3GlobalEightTwentyFifths.Q Airr_9WBRNC Width3GlobalEightTwentyFifths Q

theorem solution
    (B M c c_lo c_hi R : Int)
    (hc1 : c_lo ≤ c) (hc2 : c ≤ c_hi)
    (hf : (3 * B + 8 * c) * (M - c) ≤ R) :
    (3 * B + 8 * c_lo) * (M - c_lo) ≤ R ∨ (3 * B + 8 * c_hi) * (M - c_hi) ≤ R := by
  by_cases h1 : (3 * B + 8 * c_lo) * (M - c_lo) ≤ R
  · exact Or.inl h1
  · by_cases h2 : (3 * B + 8 * c_hi) * (M - c_hi) ≤ R
    · exact Or.inr h2
    · exfalso
      have hgt1 : R < (3 * B + 8 * c_lo) * (M - c_lo) := by omega
      have hgt2 : R < (3 * B + 8 * c_hi) * (M - c_hi) := by omega
      have hid := concave_quad_identity (3 * B) M c c_lo c_hi
      by_cases heq : c_lo = c_hi
      · have hceq : c = c_lo := by omega
        subst hceq; omega
      · have hpos : 0 < c_hi - c_lo := by omega
        have hLHS : (c_hi - c_lo) * ((3 * B + 8 * c) * (M - c)) ≤ (c_hi - c_lo) * R :=
          Int.mul_le_mul_of_nonneg_left hf (by omega)
        have hA : (c_hi - c) * R ≤ (c_hi - c) * ((3 * B + 8 * c_lo) * (M - c_lo)) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        have hB : (c - c_lo) * R ≤ (c - c_lo) * ((3 * B + 8 * c_hi) * (M - c_hi)) :=
          Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
        have hstrict : (c_hi - c_lo) * R
            < (c_hi - c) * ((3 * B + 8 * c_lo) * (M - c_lo))
            + (c - c_lo) * ((3 * B + 8 * c_hi) * (M - c_hi)) := by
          have hsumR : (c_hi - c_lo) * R = (c_hi - c) * R + (c - c_lo) * R := by
            rw [← Int.add_mul]; congr 1; omega
          by_cases hleft : c < c_hi
          · have hAs : (c_hi - c) * R < (c_hi - c) * ((3 * B + 8 * c_lo) * (M - c_lo)) :=
              Int.mul_lt_mul_of_pos_left hgt1 (by omega)
            omega
          · have hright : c_lo < c := by omega
            have hBs : (c - c_lo) * R < (c - c_lo) * ((3 * B + 8 * c_hi) * (M - c_hi)) :=
              Int.mul_lt_mul_of_pos_left hgt2 (by omega)
            omega
        have hex : 0 ≤ 8 * ((c_hi - c) * (c - c_lo) * (c_hi - c_lo)) :=
          Int.mul_nonneg (by omega) (Int.mul_nonneg (Int.mul_nonneg (by omega) (by omega)) (by omega))
        omega
