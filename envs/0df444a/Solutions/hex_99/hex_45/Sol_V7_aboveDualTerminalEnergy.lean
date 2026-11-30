-- Prove2me | solution 1 for V7.aboveDualTerminalEnergy
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:13:41.104583+00:00
-- url     : https://prove2.me/submissions/3e9c4e49-e732-412e-8c53-9ae6f0269178

import Definitions.hex_43.hex_ed.Def_V7_Proofs_Stage4AboveTwoPrimalRepair_Closure
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Definitions.hex_ce.hex_16.Def_V7_Proofs_Stage4AboveTwoDualPhase_DualEnergy
import Theorems.hex_81.hex_80.Thm_V7_Stage4AboveTwoDualPhase_dualTerminalEnergy

set_option autoImplicit true
open scoped BigOperators
open V7
namespace V7
theorem _root_.solution (p : ℝ) (hp : 2 < p) (n : ℕ)
    (data : AboveDualPhaseData p d n)
    (hass : AboveDualPhaseAssumptions data) :
    aboveHstar p (data.oracle.gradient (data.q n)) ≤
      (data.oracle.value (data.q 0) -
        sInf (Set.range data.oracle.value)) / data.u n +
      aboveErrorSum p n data.u data.dw :=
  Stage4AboveTwoDualPhase.dualTerminalEnergy p hp n data hass
end V7
