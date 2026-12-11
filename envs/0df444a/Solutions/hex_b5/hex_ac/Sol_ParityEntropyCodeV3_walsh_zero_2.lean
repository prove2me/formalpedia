-- Prove2me | solution 2 for ParityEntropyCodeV3.walsh_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T13:57:55.199626+00:00
-- url     : https://prove2.me/submissions/59a4845a-a5b2-4a72-8809-7b8443ae4bc7

import Definitions.hex_11.hex_05.Def_ParityEntropyCodeV3_9WDAA5

open ParityEntropyCodeV3

theorem solution (n x : Nat) : walsh n 0 x = 1 := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [walsh, ih]
