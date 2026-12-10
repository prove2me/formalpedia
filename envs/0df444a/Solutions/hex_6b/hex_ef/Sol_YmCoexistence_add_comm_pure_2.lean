-- Prove2me | solution 2 for YmCoexistence.add_comm_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T19:23:39.825421+00:00
-- url     : https://prove2.me/submissions/71d3c302-3c6a-4de5-a9e4-944b67208c07

import Definitions.hex_6d.hex_d7.Def_CoexistenceCerts_9KYSKD
import Theorems.hex_f3.hex_a4.Thm_YmCoexistence_succ_add_pure
import Theorems.hex_49.hex_79.Thm_YmCoexistence_zero_add_pure

open YmCoexistence

theorem solution (a b : Nat) : a + b = b + a := by
  induction b with
  | zero =>
    rw [zero_add_pure]
    rfl
  | succ k ih =>
    rw [succ_add_pure]
    exact congrArg Nat.succ ih
