-- Prove2me | solution 1 for GroundTheory.Arith.SchemeCoh.isConnected_closedFibre_of_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T15:05:48.225805+00:00
-- url     : https://prove2.me/submissions/43dec1d7-0211-430d-b911-c88cfdd7788c

import Mathlib
import Definitions.hex_f8.hex_e8.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiLocal
import Definitions.hex_c1.hex_57.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_ZariskiSplit
import Theorems.hex_e8.hex_10.Thm_GroundTheory_Arith_SchemeCoh_false_of_split
import Theorems.hex_4d.hex_a4.Thm_GroundTheory_Arith_SchemeCoh_isClosed_closedFibre
import Theorems.hex_33.hex_98.Thm_GroundTheory_Arith_SchemeCoh_Scheme_Modules_SupportedIn_univ


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Arith GroundTheory.Arith.SchemeCoh
open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace Limits IsLocalRing MonoidalCategory
universe u
noncomputable section
attribute [local instance] algebraOfOver
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] {X : Scheme.{u}}
  [X.Over (Spec (.of A))]
variable {W₁ W₂ : X.Opens} (hcov : W₁ ⊔ W₂ = ⊤)
  (hdisj : Disjoint ((W₁ ⊓ W₂ : X.Opens) : Set X) (closedFibre (A := A) X))
variable {A : Type u} [CommRing A] [IsNoetherianRing A] [IsLocalRing A] {X : Scheme.{u}}
  [X.Over (Spec (.of A))]
namespace GroundTheory.Arith.SchemeCoh
theorem _root_.solution [IsProper (X ↘ Spec (.of A))]
    (hΓ : Function.Bijective (algebraMap A Γ(X, ⊤)))
    (hsurj : ∀ x : (∀ n, Sheaf.H.{u} (modulesAb (fibreQuot A X n)) 0),
      x ∈ towerLimit (fibreTower A X) → x 0 ∈ LinearMap.range
      (H.linearMap.{u} A (quotPowπ (maximalIdeal A) (𝟙_ X.Modules) 0) 0)) :
    _root_.IsConnected (closedFibre (A := A) X) := by
  refine ⟨?_, ?_⟩
  ·
    have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace (X ↘ Spec (.of A))
    have hinj : Function.Injective (X ↘ Spec (.of A)).appTop := by
      intro r s hrs
      obtain ⟨r', rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv).2 r
      obtain ⟨s', rfl⟩ := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of A)).inv).2 s
      have : algebraMap A Γ(X, ⊤) r' = algebraMap A Γ(X, ⊤) s' := hrs
      rw [hΓ.1 this]
    have : IsDominant (X ↘ Spec (.of A)) := isDominant_of_of_appTop_injective hinj
    have hrange : Set.range (X ↘ Spec (.of A)).base = Set.univ := by
      rw [← ((X ↘ Spec (.of A)).isClosedMap.isClosed_range).closure_eq]
      exact (X ↘ Spec (.of A)).denseRange.closure_range
    obtain ⟨x, hx⟩ : closedPoint A ∈ Set.range (X ↘ Spec (.of A)).base := hrange ▸ trivial
    exact ⟨x, hx⟩
  · intro u v hu hv hsub hu' hv'
    by_contra hne
    set X₀ := closedFibre (A := A) X
    have hX₀ : IsOpen X₀ᶜ := isClosed_closedFibre.isOpen_compl
    let W₁ : X.Opens := ⟨u ∪ X₀ᶜ, hu.union hX₀⟩
    let W₂ : X.Opens := ⟨v ∪ X₀ᶜ, hv.union hX₀⟩
    have hcov : W₁ ⊔ W₂ = ⊤ := by
      apply le_antisymm le_top
      intro x _
      by_cases hx : x ∈ X₀
      · rcases hsub hx with h | h
        · exact Or.inl (Or.inl h)
        · exact Or.inr (Or.inl h)
      · exact Or.inl (Or.inr hx)
    have hdisj : Disjoint ((W₁ ⊓ W₂ : X.Opens) : Set X) X₀ := by
      rw [Set.disjoint_left]
      rintro x ⟨h₁, h₂⟩ hx
      rcases h₁ with h₁ | h₁
      · rcases h₂ with h₂ | h₂
        · exact hne ⟨x, hx, h₁, h₂⟩
        · exact h₂ hx
      · exact h₁ hx
    obtain ⟨x₁, hx₁, hx₁u⟩ := hu'
    obtain ⟨x₂, hx₂, hx₂v⟩ := hv'
    exact false_of_split hcov hdisj hΓ.2 hsurj hx₁ (Or.inl hx₁u) hx₂ (Or.inl hx₂v)
end GroundTheory.Arith.SchemeCoh
