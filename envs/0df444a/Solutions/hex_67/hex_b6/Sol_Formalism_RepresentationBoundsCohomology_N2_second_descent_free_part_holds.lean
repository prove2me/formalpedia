-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N2.second_descent_free_part_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:27:40.835478+00:00
-- url     : https://prove2.me/submissions/760d36e5-4db5-4be5-92ae-ea0c68b0e674

import Definitions.hex_a3.hex_f6.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_UnitLemmaCaseALevelZero
import Definitions.hex_da.hex_5b.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_ExtensionCocycleProofs_SecondDescentFreePartHolds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N2
open Polynomial
namespace Formalism.RepresentationBoundsCohomology.N2
theorem _root_.solution : Stat2Free := by
  intro ℓ A _ D D' _ _ _ _ S hPP hgen hl hind x hx hφx
  let T : Set D' := {w | ∃ y : Fin ℓ → D, (∀ k, y k ∈ S.P') ∧ w = ∑ k : Fin ℓ, S.π ^ (k : ℕ) • S.φ (y k)}
  have hT0 : (0 : D') ∈ T := ⟨0, fun _ => S.P'.zero_mem, by simp⟩
  have hTadd : ∀ w₁ ∈ T, ∀ w₂ ∈ T, w₁ + w₂ ∈ T := by
    rintro _ ⟨y₁, hy₁, rfl⟩ _ ⟨y₂, hy₂, rfl⟩
    exact ⟨y₁ + y₂, fun k => S.P'.add_mem (hy₁ k) (hy₂ k), by
      simp [map_add, smul_add, Finset.sum_add_distrib]⟩
  have hTsum : ∀ (s : Finset (Fin ℓ)) (f : Fin ℓ → D'), (∀ k ∈ s, f k ∈ T) → ∑ k ∈ s, f k ∈ T := by
    intro s f
    induction s using Finset.induction_on with
    | empty =>
      intro _
      simpa using hT0
    | insert a s ha ih =>
      intro hf
      rw [Finset.sum_insert ha]
      exact hTadd _ (hf a (Finset.mem_insert_self a s)) _
        (ih (fun k hk => hf k (Finset.mem_insert_of_mem hk)))
  have hL : ∀ (g : A) (y : D), y ∈ S.P' → g • S.φ y ∈ T := by
    intro g y hy
    obtain ⟨e, he⟩ := hgen g
    refine ⟨fun k => e k • y, fun k => S.P'.smul_mem _ hy, ?_⟩
    rw [he, Finset.sum_smul]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [S.φ_smul, mul_smul]
  have hall : ∀ w ∈ Submodule.span A (S.φ '' (S.P' : Set D)), w ∈ T := by
    intro w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨y, hy, rfl⟩ := hw
      simpa using hL 1 y hy
    | zero => exact hT0
    | add w₁ w₂ _ _ h₁ h₂ => exact hTadd _ h₁ _ h₂
    | smul g w _ hw =>
      obtain ⟨y, hy, rfl⟩ := hw
      rw [Finset.smul_sum]
      refine hTsum _ _ (fun k _ => ?_)
      rw [smul_smul]
      exact hL _ _ (hy k)
  obtain ⟨y, hy, hxy⟩ := hall _ hφx
  let k0 : Fin ℓ := ⟨0, hl⟩
  have hx' : ∀ k, (if k = k0 then x else 0) - y k ∈ S.P := by
    intro k
    refine S.P.sub_mem ?_ (hPP (hy k))
    split_ifs
    · exact hx
    · exact S.P.zero_mem
  have hterm : ∀ k : Fin ℓ, S.π ^ (k : ℕ) • S.φ (if k = k0 then x else 0) = if k = k0 then S.φ x else 0 := by
    intro k
    split_ifs with hk
    · subst hk
      simp [k0]
    · simp
  have hsum : ∑ k : Fin ℓ, S.π ^ (k : ℕ) • S.φ ((fun k => (if k = k0 then x else 0) - y k) k) = 0 := by
    simp only [map_sub, smul_sub, Finset.sum_sub_distrib]
    rw [← hxy, Finset.sum_congr rfl (fun k _ => hterm k)]
    simp
  have h0 := hind (fun k => (if k = k0 then x else 0) - y k) hx' hsum k0
  have hx0 : x = y k0 := by simpa [sub_eq_zero] using h0
  rw [hx0]
  exact hy k0
end Formalism.RepresentationBoundsCohomology.N2
