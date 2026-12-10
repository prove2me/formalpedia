-- Prove2me | solution 1 for RechtReHigherDegrees.refute_upper_m21_n22
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:30:31.157439+00:00
-- url     : https://prove2.me/submissions/c154bbfd-1d58-4782-9a35-1aca734886e7

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution :
    validFamily 22 11 4 ∧
    transferDen 21 22 4 > 0 ∧
    transferNum 21 22 11 4 > transferDen 21 22 4 := by
  refine ⟨by unfold validFamily; decide, by decide, by decide⟩
