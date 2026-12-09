-- Prove2me | solution 1 for Airr_9TJVTH.add_comm_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:17:20.99553+00:00
-- url     : https://prove2.me/submissions/56aeed22-11f4-4be2-8a1a-8dbc6f9bac73

import Definitions.hex_62.hex_e6.Def_Core_9TJVTH

open Airr_9TJVTH

theorem solution (a : Nat) : ∀ b : Nat, a + b = b + a
  | 0 => (Nat.zero_add a).symm
  | b + 1 =>
    have ih := solution a b
    have h1 : a + (b + 1) = (a + b) + 1 := rfl
    have h2 : (b + a) + 1 = (b + 1) + a := (Nat.succ_add b a).symm
    h1.trans ((congrArg Nat.succ ih).trans h2)
