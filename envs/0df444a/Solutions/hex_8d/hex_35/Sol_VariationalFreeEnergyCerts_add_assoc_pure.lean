-- Prove2me | solution 1 for VariationalFreeEnergyCerts.add_assoc_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:36:17.721439+00:00
-- url     : https://prove2.me/submissions/7762b526-438e-43a0-9725-9381fda1f3d8

import Definitions.hex_1d.hex_4b.Def_VariationalFreeEnergyCerts_9EQ96Z

open VariationalFreeEnergyCerts

theorem solution (a b c : Nat) : (a + b) + c = a + (b + c) := by
  induction c with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih
