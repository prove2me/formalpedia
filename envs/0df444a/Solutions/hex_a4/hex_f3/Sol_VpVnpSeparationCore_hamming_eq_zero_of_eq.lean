-- Prove2me | solution 1 for VpVnpSeparationCore.hamming_eq_zero_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T07:36:37.342986+00:00
-- url     : https://prove2.me/submissions/d833009c-bb17-407d-99c7-b62a8cb676da

import Definitions.hex_1b.hex_11.Def_VpVnpSeparationCore_91RAWQ

open VpVnpSeparationCore

theorem solution {d : Nat} (x : Fin d → Bool) : hamming x x = 0 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    unfold hamming
    simp [ih]
