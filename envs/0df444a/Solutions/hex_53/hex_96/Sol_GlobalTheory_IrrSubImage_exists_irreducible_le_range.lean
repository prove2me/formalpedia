-- Prove2me | solution 1 for GlobalTheory.IrrSubImage.exists_irreducible_le_range
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:42:07.768376+00:00
-- url     : https://prove2.me/submissions/204dcfd0-1325-4ff9-a7da-bd8e2433ce04

import Mathlib
import Definitions.hex_84.hex_06.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsUnitarisableOfCharIff
import Definitions.hex_03.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubquotientSemisimpleRestriction
import Theorems.hex_8e.hex_7d.Thm_GlobalTheory_IrrSubImage_exists_irreducible_of_atom
import Theorems.hex_d3.hex_f1.Thm_GlobalTheory_IrrSubImage_exists_atom_of_semisimple
import Theorems.hex_d3.hex_d5.Thm_GlobalTheory_IrrSubImage_isIrreducible_subQuot
import Theorems.hex_c8.hex_4f.Thm_GlobalTheory_IrrSubImage_isSubquotient_subQuot
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL
open GlobalTheory GlobalTheory.IrrSubImage
variable {k H V Y Q : Type} [Field k] [Group H] [AddCommGroup V] [Module k V] [AddCommGroup Y]
  [Module k Y] [AddCommGroup Q] [Module k Q]
namespace GlobalTheory.IrrSubImage
theorem _root_.solution : ∀ (L H : Type) [Group L] [Group H] (s : H →* L) (X : Type)
    [AddCommGroup X] [Module ℂ X] (σ : Representation ℂ L X), GlobalTheory.SmGL.HasFiniteLength σ →
    (∀ (Z : Type) [AddCommGroup Z] [Module ℂ Z] (τ : Representation ℂ L Z), GlobalTheory.SmGL.IsSubquotient τ σ →
      τ.IsIrreducible → Representation.IsSemisimpleRepresentation (τ.comp s)) →
    ∀ (S : Subrepresentation (σ.comp s)) (Y : Type) [AddCommGroup Y] [Module ℂ Y]
      (η : Representation ℂ H Y) (F : S.toRepresentation.IntertwiningMap η), F ≠ 0 →
      ∃ R : Subrepresentation η, R.toRepresentation.IsIrreducible ∧
        R.toSubmodule ≤ LinearMap.range F.toLinearMap := by
  intro L H _ _ s X _ _ σ hfl hss S Y _ _ η
  have φ := Subrepresentation.subrepresentationSubmoduleOrderIso (ρ := σ)
  rw [HasFiniteLength, isFiniteLength_iff_isNoetherian_isArtinian, isNoetherian_iff',
    isArtinian_iff] at hfl
  obtain ⟨hN, hA⟩ := hfl
  haveI : WellFoundedGT (Subrepresentation σ) := φ.toOrderEmbedding.wellFoundedGT
  haveI : WellFoundedLT (Submodule (MonoidAlgebra ℂ L) σ.asModule) := ⟨hA⟩
  haveI : WellFoundedLT (Subrepresentation σ) := φ.toOrderEmbedding.wellFoundedLT
  suffices key : ∀ M : Subrepresentation σ, ∀ S : Subrepresentation (σ.comp s),
      S.toSubmodule ≤ M.toSubmodule → ∀ F : S.toRepresentation.IntertwiningMap η, F ≠ 0 →
      ∃ R : Subrepresentation η, R.toRepresentation.IsIrreducible ∧
        R.toSubmodule ≤ LinearMap.range F.toLinearMap from
    fun F hF => key ⊤ S le_top F hF
  intro M
  induction M using WellFoundedLT.induction with
  | _ M ih =>
  intro S hSM F hF
  obtain ⟨x₁, hx₁⟩ : ∃ x, F x ≠ 0 := by
    by_contra h
    push_neg at h
    exact hF (by ext x; exact h x)
  have hMbot : ⊥ < M := by
    refine bot_lt_iff_ne_bot.2 fun h => hx₁ ?_
    have h1 : (x₁ : X) ∈ M.toSubmodule := hSM x₁.2
    rw [h] at h1
    have h0 : x₁ = 0 := Subtype.ext ((Submodule.mem_bot ℂ).1 h1)
    rw [h0, map_zero]
  obtain ⟨M', hM'lt, hM'max⟩ :=
    (wellFounded_gt (α := Subrepresentation σ)).has_min {W | W < M} ⟨⊥, hMbot⟩
  have hM'lt' : M' < M := hM'lt
  let M'H : Subrepresentation (σ.comp s) :=
    ⟨M'.toSubmodule, fun h _ hv => M'.apply_mem_toSubmodule (s h) hv⟩
  by_cases hcase : ∃ x : S.toSubmodule, (x : X) ∈ M'.toSubmodule ∧ F x ≠ 0
  · obtain ⟨x, hxM', hFx⟩ := hcase
    let S' : Subrepresentation (σ.comp s) := S ⊓ M'H
    have hle : S'.toSubmodule ≤ S.toSubmodule := inf_le_left
    let F' : S'.toRepresentation.IntertwiningMap η :=
      ⟨F.toLinearMap ∘ₗ Submodule.inclusion hle, fun h => by
        ext v
        exact F.isIntertwining _ _ h (Submodule.inclusion hle v)⟩
    have hF' : F' ≠ 0 := by
      intro h0
      apply hFx
      have h2 : F' ⟨x, x.2, hxM'⟩ = 0 := by rw [h0]; rfl
      exact h2
    obtain ⟨R, hR, hRle⟩ := ih M' hM'lt' S' inf_le_right F' hF'
    refine ⟨R, hR, hRle.trans ?_⟩
    rintro _ ⟨v, rfl⟩
    exact ⟨Submodule.inclusion hle v, rfl⟩
  · push_neg at hcase
    have hirr := isIrreducible_subQuot M M' hM'lt' (fun W hW h => hM'max W hW h)
    have hssτ := hss _ (subQuot M M') (isSubquotient_subQuot M M') hirr
    let q : S.toRepresentation.IntertwiningMap ((subQuot M M').comp s) :=
      ⟨(Submodule.mkQ _) ∘ₗ Submodule.inclusion hSM, fun h => LinearMap.ext fun _ => rfl⟩
    have hker : ∀ x, q x = 0 → F x = 0 := fun x hx =>
      hcase x ((Submodule.Quotient.mk_eq_zero (M'.toSubmodule.comap M.toSubmodule.subtype)).1 hx)
    obtain ⟨A, hA, x₀, hx₀, hF₀⟩ := exists_atom_of_semisimple hssτ F q hker hF
    exact exists_irreducible_of_atom F q hker A hA x₀ hx₀ hF₀
end GlobalTheory.IrrSubImage
