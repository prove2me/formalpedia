-- Prove2me | solution 1 for GlobalTheory.Pass.stepSub_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:19:01.023246+00:00
-- url     : https://prove2.me/submissions/62958b44-74b8-45bf-8e4c-5fccbb210be7

import Mathlib
import Definitions.hex_ce.hex_4e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_StepJumpDirect
import Definitions.hex_27.hex_01.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousOfMulLeftDvr
import Definitions.hex_3b.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TwistedGaloisRepCharacterBlocks
import Theorems.hex_70.hex_63.Thm_GlobalTheory_Pass_subTw_blocks


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module GlobalTheory.Pass
open GlobalTheory GlobalTheory.Pass
namespace GlobalTheory.Pass
theorem _root_.solution : StepSub := by
  intro D i r ρ hr π hd Xs hπ
  obtain ⟨e, he⟩ := hd
  exact subTw_blocks D i r ρ hr π e he Xs hπ
end GlobalTheory.Pass
