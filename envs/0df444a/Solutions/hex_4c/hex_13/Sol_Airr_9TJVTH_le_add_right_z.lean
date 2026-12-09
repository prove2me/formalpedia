-- Prove2me | solution 1 for Airr_9TJVTH.le_add_right_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T10:18:27.16906+00:00
-- url     : https://prove2.me/submissions/ba5ae829-7e35-45c2-9e47-83b6b2e774da

import Definitions.hex_62.hex_e6.Def_Core_9TJVTH

open Airr_9TJVTH

theorem solution (a : Nat) : ∀ b : Nat, a ≤ a + b
  | 0 => Nat.le.refl
  | b + 1 => Nat.le.step (solution a b)
