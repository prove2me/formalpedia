-- Prove2me | solution 1 for RechtReHigherDegrees.refute_m7_n8
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:29:08.006326+00:00
-- url     : https://prove2.me/submissions/a3c332f4-5fb7-4aae-9523-22a4eaa09246

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution :
    validFamily 8 21 10 ∧
    transferDen 7 8 10 > 0 ∧
    transferNum 7 8 21 10 < -transferDen 7 8 10 := by
  refine ⟨by unfold validFamily; decide, by decide, by decide⟩
