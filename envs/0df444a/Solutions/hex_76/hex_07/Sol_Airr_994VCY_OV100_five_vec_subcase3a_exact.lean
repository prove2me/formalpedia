-- Prove2me | solution 1 for Airr_994VCY.OV100.five_vec_subcase3a_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:30:41.34461+00:00
-- url     : https://prove2.me/submissions/e4e3aca6-ff8e-4d8d-8253-e001c8c88111

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution (D L : Int) (hlo : 40 * D ≤ 27 * L) (hhi : 6 * L ≤ 11 * D) :
    81 * L * (5 * D - 2 * L) - 44 * (2 * D * (5 * D - 2 * L) + D * L) =
    (11 * D - 6 * L) * (27 * L - 40 * D) ∧
    44 * (2 * D * (5 * D - 2 * L) + D * L) ≤ 81 * L * (5 * D - 2 * L) := by
  have hid : 81 * L * (5 * D - 2 * L) - 44 * (2 * D * (5 * D - 2 * L) + D * L) =
      (11 * D - 6 * L) * (27 * L - 40 * D) := by
    have c1 : L * D = D * L := Int.mul_comm _ _
    have kD5 : ∀ t : Int, D * (5 * t) = 5 * (D * t) := fun t => Int.mul_left_comm D 5 t
    have kD2 : ∀ t : Int, D * (2 * t) = 2 * (D * t) := fun t => Int.mul_left_comm D 2 t
    have kD27 : ∀ t : Int, D * (27 * t) = 27 * (D * t) := fun t => Int.mul_left_comm D 27 t
    have kD40 : ∀ t : Int, D * (40 * t) = 40 * (D * t) := fun t => Int.mul_left_comm D 40 t
    have kL5 : ∀ t : Int, L * (5 * t) = 5 * (L * t) := fun t => Int.mul_left_comm L 5 t
    have kL2 : ∀ t : Int, L * (2 * t) = 2 * (L * t) := fun t => Int.mul_left_comm L 2 t
    have kL27 : ∀ t : Int, L * (27 * t) = 27 * (L * t) := fun t => Int.mul_left_comm L 27 t
    have kL40 : ∀ t : Int, L * (40 * t) = 40 * (L * t) := fun t => Int.mul_left_comm L 40 t
    simp only [Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc,
      kD5, kD2, kD27, kD40, kL5, kL2, kL27, kL40, c1]
    omega
  have hnn : 0 ≤ (11 * D - 6 * L) * (27 * L - 40 * D) := Int.mul_nonneg (by omega) (by omega)
  exact ⟨hid, by omega⟩
