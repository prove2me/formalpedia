-- Prove2me | solution 1 for YmPotentialScreening.zero_mul_pure
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T04:30:08.537966+00:00
-- url     : https://prove2.me/submissions/253f8742-f529-4d7b-a9a9-2264b5007dac

import Definitions.hex_44.hex_48.Def_PotentialScreeningCerts_9HD9T9

open YmPotentialScreening

theorem solution (a : Nat) : 0 * a = 0 := by
  induction a with
  | zero => rfl
  | succ k ih => exact ih
