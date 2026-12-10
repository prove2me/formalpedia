-- Prove2me | solution 1 for YM227.add_assoc_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:19:38.377357+00:00
-- url     : https://prove2.me/submissions/793bb307-2b3f-4037-9f19-edd4a45e8bec

import Definitions.hex_9f.hex_d9.Def_Core_851T1K

open YM227

theorem solution (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (solution a b c)
