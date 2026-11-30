-- Prove2me | solution 1 for V7.abovePhaseOneHorizonBound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:09:15.43456+00:00
-- url     : https://prove2.me/submissions/f827aa37-150e-4718-8881-37c18704174d

import Definitions.hex_ce.hex_16.Def_V7_Proofs_Stage4AboveTwoDualPhase_DualEnergy
import Definitions.hex_c0.hex_ee.Def_V7_Proofs_Stage4AboveTwoDualPhase_PhaseBounds
import Theorems.hex_40.hex_29.Thm_V7_Stage4AboveTwoDualPhase_phaseOneHorizonBound

set_option autoImplicit true
open V7
namespace V7
theorem _root_.solution (p : ℝ) (hp : 2 < p) (delta : ℝ)
    (hdelta : 0 < delta)
    (n : ℕ)
    (hn : n = Nat.ceil ((aboveHp p / delta) ^ (p / (p + 2))))
    (data : AbovePrimalPhaseData p d n)
    (hass : AbovePrimalPhaseAssumptions data) (z : Point d)
    (hzstar : data.oracle.value z = data.fstar)
    (hznorm : lpNorm p z ≤ 1)
    (hu : data.u = Stage4AboveTwoDualPhase.plateauU p (1 / p) n)
    (hdw : data.dw = Stage4AboveTwoDualPhase.plateauDw p (1 / p) n) :
    data.oracle.value (data.x n) - data.fstar ≤ delta :=
  Stage4AboveTwoDualPhase.phaseOneHorizonBound p hp delta hdelta n hn data
    hass z hzstar hznorm hu hdw
end V7
