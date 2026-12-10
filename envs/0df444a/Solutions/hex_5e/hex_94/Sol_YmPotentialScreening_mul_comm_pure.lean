-- Prove2me | solution 1 for YmPotentialScreening.mul_comm_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:30:36.569041+00:00
-- url     : https://prove2.me/submissions/f7bdd164-1177-47d3-871f-8b8139b66b98

import Definitions.hex_44.hex_48.Def_PotentialScreeningCerts_9HD9T9
import Theorems.hex_8f.hex_6d.Thm_YmPotentialScreening_mul_zero_pure
import Theorems.hex_81.hex_28.Thm_YmPotentialScreening_succ_mul_pure
import Theorems.hex_7f.hex_f6.Thm_YmPotentialScreening_zero_mul_pure

open YmPotentialScreening

theorem solution (a b : Nat) : a * b = b * a := by
  induction b with
  | zero => rw [mul_zero_pure, zero_mul_pure]
  | succ k ih =>
    change a * k + a = Nat.succ k * a
    rw [succ_mul_pure, ih]
