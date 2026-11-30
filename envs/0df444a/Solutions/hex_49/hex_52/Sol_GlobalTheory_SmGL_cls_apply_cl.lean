-- Prove2me | solution 1 for GlobalTheory.SmGL.cls_apply_cl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T14:26:26.962056+00:00
-- url     : https://prove2.me/submissions/f7fd041a-4e95-41d7-96e2-5b1bab18886f

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Theorems.hex_14.hex_2e.Thm_GlobalTheory_SmGL_jhMult_congr_left
import Theorems.hex_0b.hex_e3.Thm_GlobalTheory_SmGL_IrrRep_nonempty_equiv_rep
import Theorems.hex_05.hex_00.Thm_GlobalTheory_SmGL_cls_apply
import Theorems.hex_c9.hex_1e.Thm_GlobalTheory_JHMult_jhMult_ne_top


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
theorem _root_.solution (π : Representation ℂ G V) (h : HasFiniteLength π) (σ : IrrRep G) :
    ∃ r : ℕ, jhMult σ.ρ π = r ∧ cls π h σ.cl = r := by
  obtain ⟨φ⟩ := σ.nonempty_equiv_rep
  exact ⟨_, (ENat.coe_toNat (jhMult_ne_top σ.irr h)).symm, by rw [cls_apply, jhMult_congr_left φ]⟩
end GlobalTheory.SmGL
