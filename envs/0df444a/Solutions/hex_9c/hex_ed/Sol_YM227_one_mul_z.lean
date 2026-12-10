-- Prove2me | solution 1 for YM227.one_mul_z
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T00:20:12.145116+00:00
-- url     : https://prove2.me/submissions/208f0593-8114-4b92-a2bd-3fdbddc08795

import Definitions.hex_9f.hex_d9.Def_Core_851T1K

open YM227

theorem solution : ∀ a : Nat, 1 * a = a
  | 0 => rfl
  | a + 1 => congrArg Nat.succ (solution a)
