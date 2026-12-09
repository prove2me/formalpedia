-- Prove2me | solution 1 for YM210.zero_mul_p
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:36:06.790362+00:00
-- url     : https://prove2.me/submissions/6b2926ee-584a-4d7d-bdc3-087e6ad87882

import Definitions.hex_b1.hex_07.Def_Core_88N8AJ

open YM210

theorem solution : ∀ n : Nat, 0 * n = 0
  | 0 => rfl
  | n + 1 => solution n
