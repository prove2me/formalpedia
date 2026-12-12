-- Prove2me | solution 1 for Airr_994VCY.OV100.amgm_radical_elim_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:29:44.960635+00:00
-- url     : https://prove2.me/submissions/20f3fb66-e712-46ad-a52a-3fc56ec15a87

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY
import Theorems.hex_4e.hex_fe.Thm_Airr_994VCY_OV100_sq_nonneg

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution (D v : Int) :
    (5 * D + 16 * v) * (5 * D + 16 * v) - 320 * (D * v) = (5 * D - 16 * v) * (5 * D - 16 * v) ∧
    320 * (D * v) ≤ (5 * D + 16 * v) * (5 * D + 16 * v) := by
  have hsq := sq_nonneg (5 * D - 16 * v)
  have hid : (5 * D + 16 * v) * (5 * D + 16 * v) - 320 * (D * v) =
             (5 * D - 16 * v) * (5 * D - 16 * v) := by
    have c1 : v * D = D * v := Int.mul_comm v D
    have c2 : ∀ x, D * (5 * x) = 5 * (D * x) := fun x => Int.mul_left_comm _ _ x
    have c3 : ∀ x, D * (16 * x) = 16 * (D * x) := fun x => Int.mul_left_comm _ _ x
    have c4 : ∀ x, v * (5 * x) = 5 * (v * x) := fun x => Int.mul_left_comm _ _ x
    have c5 : ∀ x, v * (16 * x) = 16 * (v * x) := fun x => Int.mul_left_comm _ _ x
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc,
      c2, c3, c4, c5, c1]
    omega
  exact ⟨hid, by omega⟩
