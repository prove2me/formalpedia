-- Prove2me | solution 1 for GlobalTheory.T.isCuspForm_operator_act
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-10T20:57:47.006469+00:00
-- url     : https://prove2.me/submissions/f55aca8e-9d5f-4912-96de-e15cc099340f

import Mathlib
import Definitions.hex_01.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspFormOperatorAct
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_9a.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCuspFormOperatorActStatement
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_f2.hex_dd.Thm_GlobalTheory_CuspStabFin_isCuspForm_act


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : GlobalTheory.Published.AutomorphicFormsFiniteGL → ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (o : Op E a) (φ : Sm E a), IsCuspForm φ → IsCuspForm (act o φ) := by
  first | exact @GlobalTheory.CuspStabFin.isCuspForm_act | exact GlobalTheory.CuspStabFin.isCuspForm_act | (intros; apply GlobalTheory.CuspStabFin.isCuspForm_act <;> assumption)
end _root_.GlobalTheory.T
