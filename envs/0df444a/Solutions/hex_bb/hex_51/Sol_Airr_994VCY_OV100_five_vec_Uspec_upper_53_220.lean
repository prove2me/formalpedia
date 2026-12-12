-- Prove2me | solution 1 for Airr_994VCY.OV100.five_vec_Uspec_upper_53_220
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T14:30:58.445723+00:00
-- url     : https://prove2.me/submissions/ae803eef-7cba-4dea-890c-974ac6275daa

import Definitions.hex_69.hex_c9.Def_OV100Rank2S4HBSICAdditivityPinch_994VCY
import Theorems.hex_4e.hex_fe.Thm_Airr_994VCY_OV100_sq_nonneg

open Airr_994VCY.OV100 Airr_994VCY.OV100.GInt Airr_994VCY.OV100.EInt Airr_994VCY.OV100.Vec3 Airr_994VCY OV100 GInt EInt

theorem solution (D L : Int) (hD : 0 < D) (hlo : 4 * D ≤ 3 * L) :
    let Qden := (2 * L - 5 * D) * (2 * L - 5 * D) + 8 * (D * D)
    let U_num := 5 * D * Qden + 20 * L * (5 * D - L) * D - 8 * L * Qden
    53 * (L * Qden) - 44 * U_num = 15 * (3 * L - 4 * D) * ((6 * L - 11 * D) * (6 * L - 11 * D)) ∧
    44 * U_num ≤ 53 * (L * Qden) ∧
    0 < Qden := by
  dsimp only
  have hQpos : 0 < (2 * L - 5 * D) * (2 * L - 5 * D) + 8 * (D * D) := by
    have s1 := sq_nonneg (2 * L - 5 * D)
    have s2 := Int.mul_pos hD hD
    omega
  have hid :
      53 * (L * ((2 * L - 5 * D) * (2 * L - 5 * D) + 8 * (D * D))) -
      44 * (5 * D * ((2 * L - 5 * D) * (2 * L - 5 * D) + 8 * (D * D)) +
            20 * L * (5 * D - L) * D -
            8 * L * ((2 * L - 5 * D) * (2 * L - 5 * D) + 8 * (D * D))) =
      15 * (3 * L - 4 * D) * ((6 * L - 11 * D) * (6 * L - 11 * D)) := by
    have sw : ∀ t : Int, L * (D * t) = D * (L * t) := fun t => Int.mul_left_comm L D t
    have c1 : L * D = D * L := Int.mul_comm L D
    have kD2 : ∀ t : Int, D * (2 * t) = 2 * (D * t) := fun t => Int.mul_left_comm D 2 t
    have kD5 : ∀ t : Int, D * (5 * t) = 5 * (D * t) := fun t => Int.mul_left_comm D 5 t
    have kD6 : ∀ t : Int, D * (6 * t) = 6 * (D * t) := fun t => Int.mul_left_comm D 6 t
    have kD8 : ∀ t : Int, D * (8 * t) = 8 * (D * t) := fun t => Int.mul_left_comm D 8 t
    have kD11 : ∀ t : Int, D * (11 * t) = 11 * (D * t) := fun t => Int.mul_left_comm D 11 t
    have kL2 : ∀ t : Int, L * (2 * t) = 2 * (L * t) := fun t => Int.mul_left_comm L 2 t
    have kL5 : ∀ t : Int, L * (5 * t) = 5 * (L * t) := fun t => Int.mul_left_comm L 5 t
    have kL6 : ∀ t : Int, L * (6 * t) = 6 * (L * t) := fun t => Int.mul_left_comm L 6 t
    have kL8 : ∀ t : Int, L * (8 * t) = 8 * (L * t) := fun t => Int.mul_left_comm L 8 t
    have kL11 : ∀ t : Int, L * (11 * t) = 11 * (L * t) := fun t => Int.mul_left_comm L 11 t
    simp only [Int.mul_add, Int.sub_mul, Int.mul_sub, Int.mul_assoc,
      kD2, kD5, kD6, kD8, kD11, kL2, kL5, kL6, kL8, kL11, sw, c1]
    omega
  have hnn : 0 ≤ 15 * (3 * L - 4 * D) * ((6 * L - 11 * D) * (6 * L - 11 * D)) :=
    Int.mul_nonneg (by omega) (sq_nonneg (6 * L - 11 * D))
  exact ⟨hid, by omega, hQpos⟩
