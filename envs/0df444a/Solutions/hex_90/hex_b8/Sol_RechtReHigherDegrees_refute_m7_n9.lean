-- Prove2me | solution 1 for RechtReHigherDegrees.refute_m7_n9
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:29:24.472775+00:00
-- url     : https://prove2.me/submissions/5f73dc74-e0b6-4362-9052-d50cd84f8a43

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution :
    validFamily 9 12 5 ∧
    transferDen 7 9 5 > 0 ∧
    transferNum 7 9 12 5 < -transferDen 7 9 5 := by
  refine ⟨by unfold validFamily; decide, by decide, by decide⟩
