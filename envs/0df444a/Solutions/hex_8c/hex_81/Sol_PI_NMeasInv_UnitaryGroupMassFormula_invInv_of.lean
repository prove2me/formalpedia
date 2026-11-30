-- Prove2me | solution 1 for PI.NMeasInv.UnitaryGroupMassFormula.invInv_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-25T10:46:14.119565+00:00
-- url     : https://prove2.me/submissions/0dc08001-70d1-4a25-b792-e5016ad30486

import Mathlib
import Definitions.hex_d4.hex_df.Def_Formalism_PeriodIntegrals_NMeasInv
import Definitions.hex_ae.hex_6e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureInverseContraction_RightInvOfContract
import Definitions.hex_b4.hex_9f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureDecomposition_ContinuousUMatApply
import Definitions.hex_2e.hex_8d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureDecomposition_HaarSub
import Definitions.hex_a2.hex_9c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureDecomposition_ModOne
import Definitions.hex_76.hex_39.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureDecomposition_InstLeftInvMuInf
import Definitions.hex_8e.hex_5c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureDecomposition_InstAll
import Definitions.hex_df.hex_1f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_MeasureInverseContraction_Development
import Theorems.hex_fb.hex_bf.Thm_PI_NMeasInv_UnitaryGroupMassFormula_haarOn_of
import Theorems.hex_47.hex_48.Thm_PI_NMeasInv_UnitaryGroupMassFormula_invInv_of_right
import Theorems.hex_95.hex_6c.Thm_PI_ScMuExists_UnitaryGroupMassFormula_isClosed_Ninf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField
open PI PI.NMeasInv PI.NMeasInv.UnitaryGroupMassFormula
namespace PI.NMeasInv.UnitaryGroupMassFormula
theorem _root_.solution (hR : RightInv) : InvInv := by
  intro I r e f z h μ hμ
  exact invInv_of_right (PI.ScMuExists.UnitaryGroupMassFormula.NSub I e z) (PI.ScMuExists.UnitaryGroupMassFormula.isClosed_Ninf (I := I) (e := e) (z := z))
    (haarOn_of I e z μ hμ) (hR I r e f z h μ hμ)
end PI.NMeasInv.UnitaryGroupMassFormula
