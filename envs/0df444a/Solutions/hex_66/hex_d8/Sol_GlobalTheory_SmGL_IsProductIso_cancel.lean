-- Prove2me | solution 1 for GlobalTheory.SmGL.IsProductIso.cancel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T15:01:00.24606+00:00
-- url     : https://prove2.me/submissions/e6c0e655-6c9f-480f-90d9-7cb522838148

import Mathlib
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Definitions.hex_8f.hex_b8.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_NotInSupportOfSubsingleton
import Definitions.hex_3c.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JhMultSubAddQuot
import Definitions.hex_84.hex_5e.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_NontrivialOfIrreducible
import Definitions.hex_d3.hex_63.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_ExistsCellOfIsSubquotient
import Theorems.hex_15.hex_f4.Thm_GlobalTheory_SmGL_clsGL_irr
import Theorems.hex_2d.hex_25.Thm_GlobalTheory_SmGL_clsGL_congr
import Theorems.hex_af.hex_05.Thm_GlobalTheory_SmGL_IrrRep_hasFiniteLength


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.JHMult
open GlobalTheory
open GlobalTheory.SmGL
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {V W U : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  [AddCommGroup U] [Module ℂ U]
variable {A : Type 1} [CommRing A] {Ψ : GrothGL k ≃+ A}
namespace GlobalTheory.SmGL
namespace IsProductIso
theorem _root_.solution [IsDomain A] (hΨ : IsProductIso k Ψ) {r t : ℕ}
    (π₁ π₂ : IrrRep (GL (Fin r) k)) (τ : IrrRep (GL (Fin t) k))
    (φ : (prod₂ π₁.ρ τ.ρ).Equiv (prod₂ π₂.ρ τ.ρ)) : Nonempty (π₁.ρ.Equiv π₂.ρ) := by
  obtain ⟨h, e⟩ := hΨ.2 r t _ _ π₁.ρ τ.ρ π₁.hasFiniteLength τ.hasFiniteLength π₁.smooth τ.smooth
  obtain ⟨h', e'⟩ := hΨ.2 r t _ _ π₂.ρ τ.ρ π₂.hasFiniteLength τ.hasFiniteLength π₂.smooth τ.smooth
  have h0 : Ψ (clsGL τ.ρ τ.hasFiniteLength) ≠ 0 := by
    rw [clsGL_irr, map_ne_zero_iff _ Ψ.injective]
    exact Finsupp.single_ne_zero.2 one_ne_zero
  rw [clsGL_congr φ h h', e'] at e
  have h1 := Ψ.injective (mul_right_cancel₀ h0 e)
  rw [clsGL_irr, clsGL_irr, Finsupp.single_left_inj one_ne_zero] at h1
  exact IrrRep.cl_eq_iff.1 (sigma_mk_injective (β := fun n => IrrCl (GL (Fin n) k)) h1).symm
end IsProductIso
end GlobalTheory.SmGL
