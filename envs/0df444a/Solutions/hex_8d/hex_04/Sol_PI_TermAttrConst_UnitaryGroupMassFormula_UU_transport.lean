-- Prove2me | solution 1 for PI.TermAttrConst.UnitaryGroupMassFormula.UU_transport
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:52:44.934276+00:00
-- url     : https://prove2.me/submissions/7bca1e4f-dea5-4ee6-8123-87ed4f74f95e

import Mathlib
import Definitions.hex_09.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LeadMinorEMulUpper
import Definitions.hex_4e.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LocPBLatTransport
import Theorems.hex_07.hex_47.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_mem_gmap_iff
import Theorems.hex_2e.hex_99.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_sup_span_swap
import Theorems.hex_71.hex_99.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gmap_span_singleton
import Theorems.hex_16.hex_45.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gmap_sup
import Theorems.hex_1e.hex_9c.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_gmap_XLam_self
import Theorems.hex_30.hex_75.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_nlam_z_sub
import Theorems.hex_4b.hex_af.Thm_PI_TermAttrConst_UnitaryGroupMassFormula_XLam_transport

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
variable {Λ : Submodule (𝓞 E) S.V}
namespace PI.TermAttrConst.UnitaryGroupMassFormula
theorem _root_.solution {F : LFlag S r T} {F₁ F₂ : LFlag S r T'} {n m : S.V ≃ₗ[E] S.V}
    (hF : IsLift Λ F) (h₁ : IsLift Λ F₁) (hn : n ∈ NLam Λ F) (hm : m ∈ NLam Λ F₁)
    (hfr : ∀ a, frame F₂ a = n (m (frame F₁ a))) (hzt : F₂.zt = n (m F₁.zt)) :
    UU Λ F F₂ = Formalism.HermitianLatticesTheory.gmap n (UU Λ F F₁) := by
  unfold UU
  rw [gmap_sup, gmap_sup, gmap_sup, gmap_span_singleton, gmap_span_singleton, gmap_XLam_self hn,
    ← XLam_transport hn hm hfr, sup_assoc, sup_assoc (XLam Λ F ⊔ _)]
  have e1 : XLam Λ F ⊔ Submodule.span (𝓞 E) {F.zt} = XLam Λ F ⊔ Submodule.span (𝓞 E) {n F.zt} := by
    refine sup_span_swap ?_
    rw [hF.2]
    have := Submodule.neg_mem _ (nlam_z_sub hn hF.1)
    rwa [neg_sub] at this
  have e2 : XLam Λ F₂ ⊔ Submodule.span (𝓞 E) {F₂.zt} = XLam Λ F₂ ⊔ Submodule.span (𝓞 E) {n F₁.zt} := by
    refine sup_span_swap ?_
    rw [hzt, ← map_sub, XLam_transport hn hm hfr, mem_gmap_iff, LinearEquiv.symm_apply_apply, h₁.2]
    exact nlam_z_sub hm h₁.1
  rw [e1, e2]
end PI.TermAttrConst.UnitaryGroupMassFormula
