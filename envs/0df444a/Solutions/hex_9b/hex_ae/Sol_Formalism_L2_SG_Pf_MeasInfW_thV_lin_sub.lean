-- Prove2me | solution 1 for Formalism.L2.SG.Pf.MeasInfW.thV_lin_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:17:20.368421+00:00
-- url     : https://prove2.me/submissions/c7c0b0ed-acc5-4d20-8fd5-3e1fc726fcf1

import Mathlib
import Definitions.hex_95.hex_fe.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_ConjSubMulVec
import Definitions.hex_b9.hex_ad.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InfiniteMeasureTransfer_NilpotentMeasureRecursion
import Theorems.hex_40.hex_ab.Thm_Formalism_L2_SG_Pf_MeasInfW_lin_eq
import Theorems.hex_d9.hex_4c.Thm_Formalism_L2_SG_Pf_MeasInfW_thV_mulVec
import Theorems.hex_32.hex_13.Thm_Formalism_L2_SG_Pf_MeasInfW_thV_sub


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix Formalism.L2.SG.AdBridge Formalism.L2.SG.HidaSetting
open scoped TensorProduct Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.MainNotions.S (AutInst uMat)
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.MeasInfW
variable (I : AutInst) (hb : Formalism.L2.SG.AdBridge.AdBridgeIso I)
namespace Formalism.L2.SG.Pf.MeasInfW
theorem _root_.solution (g : HI I) (v : InfinitePlace I.F) (w : Fin I.n → TI I) :
    thV I v (Formalism.L2.SG.Sub.lin (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.Ainf I.F) I.cm.sig I.J g w - w) =
      (Mv I g v - 1) *ᵥ thV I v w := by
  rw [lin_eq, thV_sub, thV_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec]
end Formalism.L2.SG.Pf.MeasInfW
