-- Prove2me | solution 1 for YM210.add_assoc_p
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:34:43.529756+00:00
-- url     : https://prove2.me/submissions/0ae29ada-5ba4-4df5-bf47-0957f05615ac

import Definitions.hex_b1.hex_07.Def_Core_88N8AJ

open YM210

theorem solution (a b : Nat) : ∀ c : Nat, (a + b) + c = a + (b + c)
  | 0 => rfl
  | c + 1 => congrArg Nat.succ (solution a b c)
