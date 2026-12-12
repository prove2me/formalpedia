-- Prove2me | solution 1 for Airr_8Q9A9K.sq_lin1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:22:34.110214+00:00
-- url     : https://prove2.me/submissions/659ed485-3885-4421-867e-615ed3d77c51

import Definitions.hex_25.hex_9b.Def_BealLevel3Collapse_8Q9A9K
import Theorems.hex_c3.hex_ac.Thm_Airr_8Q9A9K_mul_c_sq

open Airr_8Q9A9K

theorem solution (a b u : Int) :
    (a + b * u) ^ 2 = a * a + (2 * a * b) * u + (b * b) * (u * u) := by
  rw [Int.pow_succ, Int.pow_one, Int.add_mul, Int.mul_add, Int.mul_add, mul_c_sq b u]
  have h1 : b * u * a = (a * b) * u := by rw [Int.mul_comm (b * u) a, ← Int.mul_assoc]
  have h2 : a * (b * u) = (a * b) * u := by rw [← Int.mul_assoc]
  have h3 : (a * b) * u + (a * b) * u = (2 * a * b) * u := by
    rw [← Int.add_mul]
    have : a * b + a * b = 2 * a * b := by
      have h2m : (2 : Int) * a = a + a := by omega
      rw [h2m, Int.add_mul]
    rw [this]
  rw [h1, h2]; omega
