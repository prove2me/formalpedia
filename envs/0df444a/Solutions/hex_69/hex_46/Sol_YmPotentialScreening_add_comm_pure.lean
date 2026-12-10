-- Prove2me | solution 1 for YmPotentialScreening.add_comm_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:29:18.736938+00:00
-- url     : https://prove2.me/submissions/98611238-fb1c-4da7-9301-41c9f45fb508

import Definitions.hex_44.hex_48.Def_PotentialScreeningCerts_9HD9T9
import Theorems.hex_ee.hex_a2.Thm_YmPotentialScreening_succ_add_pure
import Theorems.hex_02.hex_dd.Thm_YmPotentialScreening_zero_add_pure

open YmPotentialScreening

theorem solution (a b : Nat) : a + b = b + a := by
  induction b with
  | zero => rw [zero_add_pure]; rfl
  | succ k ih => rw [succ_add_pure]; exact congrArg Nat.succ ih
