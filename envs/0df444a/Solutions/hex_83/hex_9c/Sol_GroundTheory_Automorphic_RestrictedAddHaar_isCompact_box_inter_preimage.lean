-- Prove2me | solution 1 for GroundTheory.Automorphic.RestrictedAddHaar.isCompact_box_inter_preimage
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:31:49.45436+00:00
-- url     : https://prove2.me/submissions/b6e1af17-96fc-48fd-9f39-8c069d8aa8f1

import Mathlib
import Definitions.hex_b7.hex_54.Def_GroundTheory_AutomorphicForms_RestrictedHaarProduct
import Definitions.hex_8c.hex_fb.Def_GroundTheory_AutomorphicForms_RestrictedAddHaarProduct

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Set Topology
open scoped ENNReal RestrictedProduct
open GroundTheory GroundTheory.Automorphic
noncomputable section
open GroundTheory.Automorphic.RestrictedAddHaar
set_option linter.unusedSectionVars false
variable {ι : Type*} {G : ι → Type*} [∀ i, AddGroup (G i)] (C : ∀ i, AddSubgroup (G i))
variable [∀ i, TopologicalSpace (G i)]
namespace GroundTheory.Automorphic.RestrictedAddHaar
theorem _root_.solution [∀ i, IsTopologicalAddGroup (G i)] [∀ i, T2Space (G i)] (hCo : ∀ i, IsOpen (C i : Set (G i)))
    (hCc : ∀ i, IsCompact (C i : Set (G i))) (T : Finset ι) {E : Set ((i : T) → G i)}
    (hE : IsCompact E) :
    IsCompact ((box C T : Set (Πʳ i, [G i, (C i : Set (G i))])) ∩ proj C T ⁻¹' E) := by
  classical
  set S : Set ι := (↑T)ᶜ with hSdef
  have hS : cofinite ≤ 𝓟 S := le_principal_iff.2 T.finite_toSet.compl_mem_cofinite
  set W : Set ((i : ι) → G i) := {x | (fun i : T ↦ x i) ∈ E} ∩ {x | ∀ i ∈ S, x i ∈ C i} with hW
  have hWc : IsCompact W := by
    have hbig : IsCompact (Set.univ.pi fun i ↦
        if h : i ∈ T then (fun a : (j : T) → G j ↦ a ⟨i, h⟩) '' E else (C i : Set (G i))) := by
      refine isCompact_univ_pi fun i ↦ ?_
      split_ifs with h
      · exact hE.image (continuous_apply _)
      · exact hCc i
    refine hbig.of_isClosed_subset ?_ ?_
    · refine IsClosed.inter (hE.isClosed.preimage (continuous_pi fun i ↦ continuous_apply _)) ?_
      simp only [Set.ofPred_forall]
      exact isClosed_biInter fun i _ ↦
        (AddSubgroup.isClosed_of_isOpen (C i) (hCo i)).preimage (continuous_apply i)
    · rintro x ⟨hxE, hxS⟩ i -
      by_cases h : i ∈ T
      · dsimp only
        rw [dif_pos h]
        exact ⟨_, hxE, rfl⟩
      · dsimp only
        rw [dif_neg h]
        exact hxS i h
  set Z : Set (Πʳ i, [G i, (C i : Set (G i))]_[𝓟 S]) := (fun y ↦ (y : (i : ι) → G i)) ⁻¹' W with hZ
  have hZc : IsCompact Z := by
    rw [(RestrictedProduct.isEmbedding_coe_of_principal (R := G) (A := fun i ↦ (C i : Set (G i)))
      (S := S)).isCompact_iff, hZ, image_preimage_eq_inter_range, RestrictedProduct.range_coe_principal]
    rw [inter_eq_left.2 fun x hx ↦ hx.2]
    exact hWc
  have heq : (box C T : Set (Πʳ i, [G i, (C i : Set (G i))])) ∩ proj C T ⁻¹' E =
      RestrictedProduct.inclusion G (fun i ↦ (C i : Set (G i))) hS '' Z := by
    ext x
    constructor
    · rintro ⟨hxb, hxE⟩
      refine ⟨⟨x.1, Filter.eventually_principal.2 fun i hi ↦ hxb i hi⟩, ⟨hxE, fun i hi ↦ hxb i hi⟩, ?_⟩
      exact RestrictedProduct.ext _ _ fun i ↦ rfl
    · rintro ⟨y, ⟨hyE, hyS⟩, rfl⟩
      exact ⟨fun i hi ↦ hyS i hi, hyE⟩
  rw [heq]
  exact hZc.image (RestrictedProduct.continuous_inclusion hS)
end GroundTheory.Automorphic.RestrictedAddHaar
