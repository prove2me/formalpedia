-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LatModel.ratio_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T09:17:56.348735+00:00
-- url     : https://prove2.me/submissions/6bff96a0-81ab-422f-9fa5-e442599279b0

import Mathlib
import Definitions.hex_4b.hex_c7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EtaleLocalizationAtPrimeTensorOfLowHeight
import Definitions.hex_0a.hex_a5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_Bundle
import Definitions.hex_58.hex_b7.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsChartOfLineBundle

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.LatModel
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
variable {X : Scheme.{0}} {Ω : Type} [Field Ω]
variable {E E' : Type} [AddCommGroup E] [Module Ω E] [AddCommGroup E'] [Module Ω E']
variable {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {K : Type} [Fintype K] {ι : K → Type}
namespace GlobalTheory.CompanionTheory.Ar.LatModel
theorem _root_.solution {y : (Σ k, ι k) → Ω} {c : (k : K) → ι k} {p : Cpt ξ} (h : InChart ξ (seg y) c p)
    (k : K) (i : ι k) : y ⟨k, c k⟩ ≠ 0 ∧ y ⟨k, i⟩ / y ⟨k, c k⟩ ∈ regAt ξ p := by
  classical
  have h0 : ∀ l, y ⟨l, c l⟩ ≠ 0 := fun l => Finset.prod_ne_zero_iff.1 h.1 l (Finset.mem_univ _)
  refine ⟨h0 k, ?_⟩
  have := h.2 (Function.update c k i)
  have e : seg y (Function.update c k i) / seg y c = y ⟨k, i⟩ / y ⟨k, c k⟩ := by
    unfold seg
    rw [← Finset.prod_div_distrib, Finset.prod_eq_single k]
    · simp
    · intro l _ hl
      rw [Function.update_of_ne hl, div_self (h0 l)]
    · simp
  rwa [e] at this
end GlobalTheory.CompanionTheory.Ar.LatModel
