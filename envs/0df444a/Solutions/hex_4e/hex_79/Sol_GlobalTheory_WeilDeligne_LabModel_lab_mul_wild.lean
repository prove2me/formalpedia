-- Prove2me | solution 1 for GlobalTheory.WeilDeligne.LabModel.lab_mul_wild
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T12:22:41.573503+00:00
-- url     : https://prove2.me/submissions/35356009-5834-433e-a756-2a61999ffe5c

import Mathlib
import Definitions.hex_ee.hex_74.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_TeichmullerInertiaLabelCondition
import Definitions.hex_38.hex_4b.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsLabOfOrder
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.CyclotomicNorms Polynomial Module
namespace GlobalTheory.WeilDeligne.LabModel
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
variable {g : ℕ} [Fact g.Prime]
private theorem exists_rep_tameEig_eq {h : IsPlaceOver A w} (x : WD h) :
    ∃ (n : ℕ) (b : WDRep h (Fin n → ℂ)), ∀ δ : G E Ω, WD.tameEig x δ = WD.tameEig (WD.mk b) δ := by
  induction x using Quotient.inductionOn with
  | h a =>
    refine ⟨a.1, a.2, fun δ => ?_⟩
    show (WD.inePol (WD.lpTame ⟦a⟧) δ).roots = (WD.inePol (WD.lpTame (WD.mk a.2)) δ).roots
    rw [WD.lpTame_mk]
    rfl
end GlobalTheory.WeilDeligne.LabModel
end
end

set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.CyclotomicNorms Polynomial Module
open GlobalTheory GlobalTheory.WeilDeligne GlobalTheory.WeilDeligne.LabModel
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
variable {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)}
variable {g : ℕ} [Fact g.Prime]
namespace GlobalTheory.WeilDeligne.LabModel
theorem _root_.solution {h : IsPlaceOver A w} {τ : Fbar g →* ℂ} {γ u : G E Ω}
    (H : TeichmullerInertiaLabelCondition A w τ γ) (hu : u ∈ Wild E A) (x : WD h) :
    WD.lab τ (γ * u) x = WD.lab τ γ x := by
  have hγ : γ ∈ Ine (F := E) A := H.2.1
  have hu' : u ∈ Ine (F := E) A := Wild_le_Ine hu
  have H' : TeichmullerInertiaLabelCondition A w τ (γ * u) := ⟨H.1, mul_mem hγ hu', H.2.2⟩
  rw [WD.lab_eq_iff H']
  refine ⟨WD.lab_monic _ _ _, ?_⟩
  rw [WD.map_rootsBar_lab H]
  obtain ⟨n, b, hb⟩ := exists_rep_tameEig_eq x
  have hγW : γ ∈ Weil h := Ine_le_Weil h hγ
  have huW : u ∈ Weil h := Ine_le_Weil h hu'
  rw [hb, hb, WD.tameEig_mk b hγW, WD.tameEig_mk b (mul_mem hγW huW)]
  have e : (⟨γ * u, mul_mem hγW huW⟩ : Weil h) = ⟨γ, hγW⟩ * ⟨u, huW⟩ := rfl
  rw [e, map_mul, b.tamePart_ρ_of_wild (σ := ⟨u, huW⟩) hu, mul_one]
end GlobalTheory.WeilDeligne.LabModel
