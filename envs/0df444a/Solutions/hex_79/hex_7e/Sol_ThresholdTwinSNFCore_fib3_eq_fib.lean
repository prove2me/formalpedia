-- Prove2me | solution 1 for ThresholdTwinSNFCore.fib3_eq_fib
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T11:41:39.127645+00:00
-- url     : https://prove2.me/submissions/6d641356-5c14-409c-9b3e-a7e250b96979

import Definitions.hex_bf.hex_9e.Def_ThresholdTwinSNFCore_8KBTMY
import Theorems.hex_3c.hex_da.Thm_ThresholdTwinSNFCore_fib_third_recurrence

open ThresholdTwinSNFCore

theorem solution (k : Nat) : fib3 k = fib (3 * k + 2) := by
  match k with
  | 0 => rfl
  | 1 => rfl
  | k + 2 =>
      rw [fib3, solution (k + 1), solution k, fib_third_recurrence k]
