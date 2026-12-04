-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.slice_induction_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T22:26:44.661886+00:00
-- url     : https://prove2.me/submissions/8aa9e771-9f68-40f7-af60-b84d0795a3a0

import Definitions.hex_04.hex_48.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AsmCastMCastM
import Definitions.hex_d8.hex_0d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MeasurePreservingSndEmptyBlock
import Definitions.hex_df.hex_72.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowVLift
import Definitions.hex_4c.hex_4a.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_SliceInductionLevel
import Theorems.hex_91.hex_e2.Thm_Formalism_FourierDecayAlt_P_PBH_asm_pointStepT
import Theorems.hex_bf.hex_3f.Thm_Formalism_FourierDecayAlt_P_PBH_jfStep
import Theorems.hex_29.hex_80.Thm_Formalism_FourierDecayAlt_P_PBH_pointStep
import Theorems.hex_da.hex_06.Thm_Formalism_FourierDecayAlt_P_PBH_sliceStep_of


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P
theorem _root_.solution : Formalism.FourierDecayAlt.KB.SliceStep :=
  Formalism.FourierDecayAlt.P.PBH.sliceStep_of Formalism.FourierDecayAlt.P.PBH.jfStep (Formalism.FourierDecayAlt.P.PBH.asm_pointStepT Formalism.FourierDecayAlt.P.PBH.pointStep)
end Formalism.FourierDecayAlt.P
