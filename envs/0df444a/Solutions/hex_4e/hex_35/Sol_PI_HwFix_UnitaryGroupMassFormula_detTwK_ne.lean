-- Prove2me | solution 1 for PI.HwFix.UnitaryGroupMassFormula.detTwK_ne
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:31:14.53518+00:00
-- url     : https://prove2.me/submissions/d8fff395-fcad-4a09-82ea-613ed388f348

import Definitions.hex_b2.hex_2c.Def_Formalism_PeriodIntegrals_HwFixedLine
import Definitions.hex_96.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_MonomialMemGe
import Definitions.hex_57.hex_3c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_HwFixedExMain

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.L2.DIV MvPolynomial Matrix
open PI PI.HwFix PI.HwFix.UnitaryGroupMassFormula
namespace PI.HwFix.UnitaryGroupMassFormula
theorem _root_.solution {ι : Type} [Fintype ι] {n : ℕ} (lam : ι → DomWeight n) (g : ι → GL (Fin n) ℂ) :
    detTwK lam g ≠ 0 := by
  unfold Formalism.L2.DIV.detTwK Formalism.BasicNotions.detPow
  exact Finset.prod_ne_zero_iff.mpr (fun τ _ => Units.ne_zero _)
end PI.HwFix.UnitaryGroupMassFormula
