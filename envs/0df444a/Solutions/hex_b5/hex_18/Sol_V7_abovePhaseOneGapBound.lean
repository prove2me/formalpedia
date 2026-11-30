-- Prove2me | solution 1 for V7.abovePhaseOneGapBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:41:39.68662+00:00
-- url     : https://prove2.me/submissions/d2d29348-90fd-48c0-b62b-5f547a53cc6d

import Definitions.hex_ce.hex_16.Def_V7_Proofs_Stage4AboveTwoDualPhase_DualEnergy
import Definitions.hex_c0.hex_ee.Def_V7_Proofs_Stage4AboveTwoDualPhase_PhaseBounds
import Theorems.hex_5c.hex_e8.Thm_V7_Stage4AboveTwoDualPhase_phaseOnePowerBound

set_option autoImplicit true
open V7
namespace V7
theorem _root_.solution (p : ℝ) (hp : 2 < p) (n : ℕ) (hn : 1 ≤ n)
    (data : AbovePrimalPhaseData p d n)
    (hass : AbovePrimalPhaseAssumptions data) (z : Point d)
    (hzstar : data.oracle.value z = data.fstar)
    (hznorm : lpNorm p z ≤ 1)
    (hu : data.u = Stage4AboveTwoDualPhase.plateauU p (1 / p) n)
    (hdw : data.dw = Stage4AboveTwoDualPhase.plateauDw p (1 / p) n) :
    data.oracle.value (data.x n) - data.fstar ≤
      aboveHp p / (n : ℝ) ^ ((p + 2) / p) :=
  Stage4AboveTwoDualPhase.phaseOnePowerBound p hp n hn data hass z hzstar
    hznorm hu hdw
end V7
