-- Prove2me | solution 1 for YM227.zero_add_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:18:47.316515+00:00
-- url     : https://prove2.me/submissions/fac0e2cc-2263-494d-a3e9-98d595270489

import Definitions.hex_9f.hex_d9.Def_Core_851T1K

open YM227

theorem solution : ∀ a : Nat, 0 + a = a
  | 0 => rfl
  | n + 1 => congrArg Nat.succ (solution n)
