-- Prove2me | solution 1 for Airr_8Q9A9K.int_pow_emod
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T16:21:27.598773+00:00
-- url     : https://prove2.me/submissions/0d7d3418-87cc-4a60-a372-d4c93e642ea3

import Definitions.hex_25.hex_9b.Def_BealLevel3Collapse_8Q9A9K
import Theorems.hex_87.hex_2c.Thm_Airr_8Q9A9K_int_mul_emod_congr

open Airr_8Q9A9K

theorem solution (x : Int) (n : Nat) (m : Int) :
    (x ^ n) % m = ((x % m) ^ n) % m := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Int.pow_succ, Int.pow_succ]
    exact int_mul_emod_congr ih (Int.emod_emod x m).symm
