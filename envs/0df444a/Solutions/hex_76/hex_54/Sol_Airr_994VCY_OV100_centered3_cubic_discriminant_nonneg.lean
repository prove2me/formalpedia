-- Prove2me | solution 1 for Airr_994VCY.OV100.centered3_cubic_discriminant_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:29:28.371651+00:00
-- url     : https://prove2.me/submissions/a7676e52-02be-4738-873e-df5e717b3e20

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY
import Theorems.hex_4e.hex_fe.Thm_Airr_994VCY_OV100_sq_nonneg

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution (z1 z2 z3 : Int) (hsum : z1 + z2 + z3 = 0) :
    let V := z1 * z1 + z2 * z2 + z3 * z3
    let D := (z1 - z2) * (z2 - z3) * (z3 - z1)
    V * V * V - 54 * ((z1 * z2 * z3) * (z1 * z2 * z3)) = 2 * (D * D) ∧
    54 * ((z1 * z2 * z3) * (z1 * z2 * z3)) ≤ V * V * V := by
  dsimp only
  have hz : z3 = -z1 - z2 := by omega
  have hsq : 0 ≤ ((z1 - z2) * (z2 - z3) * (z3 - z1)) * ((z1 - z2) * (z2 - z3) * (z3 - z1)) :=
    sq_nonneg _
  have hid : (z1 * z1 + z2 * z2 + z3 * z3) * (z1 * z1 + z2 * z2 + z3 * z3) *
             (z1 * z1 + z2 * z2 + z3 * z3) -
             54 * ((z1 * z2 * z3) * (z1 * z2 * z3)) =
             2 * (((z1 - z2) * (z2 - z3) * (z3 - z1)) *
                  ((z1 - z2) * (z2 - z3) * (z3 - z1))) := by
    subst hz
    have h1 : ∀ x : Int, z2 * (z1 * x) = z1 * (z2 * x) := fun x => Int.mul_left_comm z2 z1 x
    have h2 : z2 * z1 = z1 * z2 := Int.mul_comm z2 z1
    simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub, Int.neg_mul, Int.mul_neg,
      Int.mul_assoc, h1, h2]
    omega
  exact ⟨hid, by omega⟩
