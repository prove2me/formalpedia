-- Prove2me | solution 1 for V7.abovePrimalTerminalGap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:19:03.493802+00:00
-- url     : https://prove2.me/submissions/cf5cae65-5263-401a-8fdc-322704e65038

import Definitions.hex_89.hex_91.Def_V7_Proofs_Stage4AboveTwo_PrimalResidual
import Definitions.hex_14.hex_8d.Def_O3_Stage3Descent
import Definitions.hex_59.hex_dd.Def_V7_Proofs_Stage4AboveTwoPrimalRepair_PrimalEnergy
import Theorems.hex_d7.hex_75.Thm_V7_Stage4AboveTwoPrimalRepair_terminalGap

set_option autoImplicit true
open V7
namespace V7
theorem _root_.solution :
    ∀ (p : ℝ), 2 < p → ∀ (d n : ℕ) (data : AbovePrimalPhaseData p d n),
      AbovePrimalPhaseAssumptions data → ∀ z,
      data.oracle.value z = data.fstar →
      data.oracle.value (data.x n) - data.fstar ≤
        (aboveH p z + aboveErrorSum p n data.u data.dw) / data.u n :=
  Stage4AboveTwoPrimalRepair.terminalGap
end V7
