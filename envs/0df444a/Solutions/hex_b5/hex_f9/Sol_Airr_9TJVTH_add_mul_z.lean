-- Prove2me | solution 1 for Airr_9TJVTH.add_mul_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:17:37.466051+00:00
-- url     : https://prove2.me/submissions/f1370b57-df7f-4652-8af0-ae6702dcdcfb

import Definitions.hex_62.hex_e6.Def_Core_9TJVTH
import Theorems.hex_8e.hex_25.Thm_Airr_9TJVTH_add_comm_z

open Airr_9TJVTH

theorem solution (a b : Nat) : ∀ c : Nat, (a + b) * c = a * c + b * c
  | 0 => rfl
  | c + 1 =>
    have ih := solution a b c
    calc
      (a + b) * (c + 1) = (a + b) * c + (a + b) := rfl
      _ = (a * c + b * c) + (a + b) := congrArg (· + (a + b)) ih
      _ = a * c + (b * c + (a + b)) := Nat.add_assoc _ _ _
      _ = a * c + ((b * c + a) + b) := congrArg (a * c + ·) (Nat.add_assoc _ _ _).symm
      _ = a * c + ((a + b * c) + b) := congrArg (fun t => a * c + (t + b)) (add_comm_z (b * c) a)
      _ = a * c + (a + (b * c + b)) := congrArg (a * c + ·) (Nat.add_assoc _ _ _)
      _ = (a * c + a) + (b * c + b) := (Nat.add_assoc _ _ _).symm
