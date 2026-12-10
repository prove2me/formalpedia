-- Prove2me | solution 1 for RechtReHigherDegrees.refute_m6_n6
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T03:28:28.722969+00:00
-- url     : https://prove2.me/submissions/8fdd7636-bcef-4b33-a4e4-2400eaaac69f

import Definitions.hex_76.hex_93.Def_RechtReHigherDegrees_99VSD5

open RechtReHigherDegrees RechtReHigherDegrees.Mat2

theorem solution :
    validFamily 6 2 1 ∧
    transferDen 6 6 1 > 0 ∧
    transferNum 6 6 2 1 * 125 = transferDen 6 6 1 * (-176) ∧
    transferNum 6 6 2 1 < -transferDen 6 6 1 := by
  refine ⟨by unfold validFamily; decide, by decide, by decide, by decide⟩
