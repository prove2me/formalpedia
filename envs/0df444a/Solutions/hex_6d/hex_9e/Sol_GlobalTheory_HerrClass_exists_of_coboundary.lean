-- Prove2me | solution 1 for GlobalTheory.HerrClass.exists_of_coboundary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T22:44:16.64998+00:00
-- url     : https://prove2.me/submissions/0a47fc98-c7d4-47ca-a82e-14e8ba03ab81

import Mathlib
import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_6a.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_HTBasis
import Definitions.hex_82.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExpStar
import Definitions.hex_29.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicCharacterPadicBasicProperties
import Definitions.hex_5b.hex_47.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCyclotomicTowerLevelGeneratorProperties
import Definitions.hex_db.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_T2SpaceLocalLatticeRepresentationSpace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HerrClass
variable {O G Γ M D : Type} [CommRing O] [Group G] [CommGroup Γ] [AddCommGroup M] [Module O M]
  [AddCommGroup D] [Module O D]
namespace GlobalTheory.HerrClass
theorem _root_.solution (a : G → M →ₗ[O] M) (φ : M →ₗ[O] M)
    (r : G →* Γ) (j : D →ₗ[O] M) (hj : Function.Injective j)
    (φD : D →ₗ[O] D) (γD : Γ → D →ₗ[O] D) (hjφ : ∀ x, j (φD x) = φ (j x))
    (hjγ : ∀ g x, j (γD (r g) x) = a g (j x))
    (decb : ∀ z, (∀ g, r g = 1 → a g z = z) → φ z - z ∈ LinearMap.range j → z ∈ LinearMap.range j)
    (Δ : Finset Γ) (h1Δ : (1 : Γ) ∈ Δ) (hl : ∀ δ ∈ Δ, ∃ g, r g = δ) (γ : Γ) (hγ : ∃ g, r g = γ)
    (y z : D) (b t : M) (hb : φ b - b = j y) (ht : φ t = t)
    (h1 : ∀ g, r g ∈ Δ → a g t - t = -(a g b - b))
    (h2 : ∀ g, r g = γ → a g t - t = j z - (a g b - b)) :
    ∃ m, (∀ δ ∈ Δ, γD δ m = m) ∧ y = φD m - m ∧ z = γD γ m - m := by
  have hf : ∀ g, r g ∈ Δ → a g (b + t) = b + t := by
    intro g hg
    rw [map_add]
    linear_combination (norm := abel) h1 g hg
  have hy : φ (b + t) - (b + t) = j y := by rw [map_add, ht, ← hb]; abel
  obtain ⟨m, hm⟩ := decb (b + t) (fun g hg => hf g (hg ▸ h1Δ)) ⟨y, hy.symm⟩
  obtain ⟨g₀, hg₀⟩ := hγ
  refine ⟨m, fun δ hδ => hj ?_, hj ?_, hj ?_⟩
  · obtain ⟨g, rfl⟩ := hl δ hδ
    rw [hjγ, hm, hf g hδ]
  · rw [map_sub, hjφ, hm, hy]
  · rw [map_sub, ← hg₀, hjγ, hm, map_add]
    linear_combination (norm := abel) -(h2 g₀ hg₀)
end GlobalTheory.HerrClass
