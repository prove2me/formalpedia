-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.QuotModel.le_of_quotEquiv_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:47:51.052919+00:00
-- url     : https://prove2.me/submissions/d10f48de-c205-4b20-adbc-c001519518b2

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_38.hex_f6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsLatFamilyLineFamZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.QuotModel
open ReciprocityTheory.ChartRestriction.G.Geo GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles GlobalTheory.CompanionTheory.Ar.Num
variable {o : Type*} [CommRing o] {Ω : Type*} [Field Ω] [Algebra o Ω]
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {V V₁ V₂ : Type*} [AddCommGroup V] [Module Ω V] [AddCommGroup V₁] [Module Ω V₁]
  [AddCommGroup V₂] [Module Ω V₂]
namespace GlobalTheory.CompanionTheory.Ar.Num.QuotModel
theorem _root_.solution {x : (Σ k, ι k) → Ω} {A A' : (∀ k, ι k) → AddSubgroup V}
    {B : (∀ k, ι k) → AddSubgroup V₁} (h : QuotEquiv o x A A' B B) {s} (hs : mseg x s ≠ 0) :
    A s ≤ A' s := by
  obtain ⟨Γ, ⟨-, h1⟩, h2⟩ := h
  intro v hv
  obtain ⟨w, hw⟩ := (h1 s hs).2.1 v hv
  have h0 := ((h1 s hs).2.2.1 w).2 ((h1 s hs).1 v w hw).2
  exact (h2 s hs).1 v (by simpa using sub_mem hw h0)
end GlobalTheory.CompanionTheory.Ar.Num.QuotModel
