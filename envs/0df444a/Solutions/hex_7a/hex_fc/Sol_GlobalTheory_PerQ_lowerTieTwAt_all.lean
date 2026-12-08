-- Prove2me | solution 1 for GlobalTheory.PerQ.lowerTieTwAt_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-08T02:45:39.058879+00:00
-- url     : https://prove2.me/submissions/52701e44-9f69-43d2-8f3b-3d2820873316

import Mathlib
import Definitions.hex_3a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LowerTieTwAt
import Definitions.hex_a5.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_EvaluationMapTrueChainFormsToFormsStatement
import Definitions.hex_ed.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIntegralCoordinatesTwistedTrueChainStatement
import Definitions.hex_64.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TwistedEvaluationBranchingAllTuplesTrueColumns
import Theorems.hex_cc.hex_95.Thm_GlobalTheory_T_evaluationMap_trueChain_forms_to_forms
import Theorems.hex_08.hex_fd.Thm_GlobalTheory_T_exists_integralCoordinates_twistedTrueChain


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.PerQ
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)) (l0 : I.Law0 l) (u : B.Word) (a : I.ι), GlobalTheory.PerQ.LowerTieTwAt (I.rec7 l Z) (I.tw l l0 Z) u a := by
  intro B X I hI l Z l0 u a
  exact ⟨(GlobalTheory.T.evaluationMap_trueChain_forms_to_forms I hI l Z l0 u a).1, (GlobalTheory.T.evaluationMap_trueChain_forms_to_forms I hI l Z l0 u a).2, GlobalTheory.T.exists_integralCoordinates_twistedTrueChain I hI l Z l0 u a⟩
end GlobalTheory.PerQ
