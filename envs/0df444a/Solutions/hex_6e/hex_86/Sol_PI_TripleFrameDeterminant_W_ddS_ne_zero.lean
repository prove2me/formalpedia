-- Prove2me | solution 1 for PI.TripleFrameDeterminant.W.ddS_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:35:34.064276+00:00
-- url     : https://prove2.me/submissions/b301ef43-fdaa-4872-a70a-4b820b0aeec5

import Mathlib
import Definitions.hex_13.hex_da.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameDeterminant_FrameB
import Definitions.hex_fe.hex_e2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameDeterminant_DetOfFrame
import Definitions.hex_25.hex_2d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameDeterminant_DdSNeZero
import Theorems.hex_a4.hex_c4.Thm_Reformulated_AutPerF_AinfInv_algebraMap_injective
import Theorems.hex_81.hex_85.Thm_Reformulated_AutPerF_BcrisPlus_algebraMap_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PI PI.TripleFrameDeterminant PI.TripleFrameDeterminant.W
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat PI.IsoDetDefs PI.FlagFrameDeterminants
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.TripleFrameDeterminant.W
theorem _root_.solution (D : D7) : ddS D ≠ 0 := by
  unfold ddS
  rw [Ne, FractionalIdeal.coeIdeal_eq_zero]
  rw [Ideal.map_eq_bot_iff_of_injective (FaithfulSMul.algebraMap_injective _ _)]
  exact differentIdeal_ne_bot
end PI.TripleFrameDeterminant.W
