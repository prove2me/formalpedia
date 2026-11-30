-- Prove2me | solution 1 for GlobalTheory.SmGL.cls_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T14:33:40.770954+00:00
-- url     : https://prove2.me/submissions/409d733a-9110-479a-9452-0a0d0aac7de8

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Theorems.hex_05.hex_00.Thm_GlobalTheory_SmGL_cls_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.JHMult
open GlobalTheory GlobalTheory.SmGL
variable (G : Type) [Group G] [TopologicalSpace G]
attribute [instance] IrrRep.acg IrrRep.mod
variable {G} {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]
namespace GlobalTheory.SmGL
theorem _root_.solution {π : Representation ℂ G V} {τ : Representation ℂ G W} (φ : π.Equiv τ)
    (h : HasFiniteLength π) (h' : HasFiniteLength τ) : cls π h = cls τ h' := by
  ext c
  rw [cls_apply, cls_apply, jhMult_congr_right _ φ]
end GlobalTheory.SmGL
