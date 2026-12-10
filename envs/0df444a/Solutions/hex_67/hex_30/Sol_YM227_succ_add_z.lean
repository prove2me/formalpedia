-- Prove2me | solution 1 for YM227.succ_add_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:19:04.636483+00:00
-- url     : https://prove2.me/submissions/30fab370-bc33-4ef1-9a8b-d515f3113f17

import Definitions.hex_9f.hex_d9.Def_Core_851T1K

open YM227

theorem solution (a : Nat) : ∀ b : Nat, (a + 1) + b = (a + b) + 1
  | 0 => rfl
  | b + 1 => congrArg Nat.succ (solution a b)
