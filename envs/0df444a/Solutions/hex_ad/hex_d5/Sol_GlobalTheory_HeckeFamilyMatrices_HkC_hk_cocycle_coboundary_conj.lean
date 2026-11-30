-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.HkC.hk_cocycle_coboundary_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:03:35.660751+00:00
-- url     : https://prove2.me/submissions/118d9363-afd8-440f-9735-09761f25f446

import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_44.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorOnCocycleMapsCocycleCoboundaryConj
import Theorems.hex_46.hex_08.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_mem_degLT_iff
import Theorems.hex_72.hex_43.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_natDegree_slP_le
import Theorems.hex_44.hex_18.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_polySlash_comp
import Theorems.hex_ac.hex_c7.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_polySlash_map
import Theorems.hex_20.hex_fc.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_matm
import Theorems.hex_8f.hex_e6.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_rep_exists
import Theorems.hex_d9.hex_30.Thm_GlobalTheory_HeckeFamilyMatrices_HkC_hk_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
noncomputable section
noncomputable section
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.HkC
namespace GlobalTheory.HeckeFamilyMatrices.HkC
theorem _root_.solution : ∀ (Γ : Subgroup SL(2, ℤ)) (w : ℕ) (ι : Type) [Fintype ι]
    (α : Matrix (Fin 2) (Fin 2) ℤ) (δ : ι → Matrix (Fin 2) (Fin 2) ℤ), 0 < α.det → IsDCReps Γ α δ →
    (∀ z ∈ Z1 Γ w, hk Γ w δ z ∈ Z1 Γ w) ∧ (∀ z ∈ B1 Γ w, hk Γ w δ z ∈ B1 Γ w) ∧
      ∀ z, cj (hk Γ w δ z) = hk Γ w δ (cj z) := by
  intro Γ w ι _ α δ hpos hD
  have hα : α.det ≠ 0 := hpos.ne'
  refine ⟨?_, ?_, ?_⟩
  · rintro z ⟨hz1, hz2⟩
    refine ⟨fun γ => ?_, fun γ γ' => ?_⟩
    · obtain ⟨π, g, hg⟩ := rep_exists hD hα γ
      rw [hk_apply w hD hα z γ π g hg]
      exact Submodule.sum_mem _ fun i _ => mem_degLT_iff.2 (natDegree_slP_le _ _ _)
    · obtain ⟨π1, g1, hg1⟩ := rep_exists hD hα γ
      obtain ⟨π2, g2, hg2⟩ := rep_exists hD hα γ'
      have hg : ∀ i, δ i * mat ↑(γ * γ') = mat ↑(g1 i * g2 (π1 i)) * δ ((π1.trans π2) i) := by
        intro i
        rw [matm, matm, ← mul_assoc, hg1, mul_assoc, hg2, ← mul_assoc]
        rfl
      rw [hk_apply w hD hα z _ _ _ hg, hk_apply w hD hα z γ π1 g1 hg1, hk_apply w hD hα z γ' π2 g2 hg2,
        map_sum]
      simp only [hz2, map_add, Finset.sum_add_distrib, Equiv.trans_apply]
      have hs := Equiv.sum_comp π1 (fun j => slP w (δ (π2 j)) (z (g2 j)))
      rw [hs, add_left_inj]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [polySlash_comp _ _ _ _ (mem_degLT_iff.1 (hz1 _)), polySlash_comp _ _ _ _ (mem_degLT_iff.1 (hz1 _)),
        ← hg2 (π1 i)]
  · rintro z ⟨⟨p, hp⟩, rfl⟩
    have hp' : p.natDegree ≤ w := mem_degLT_iff.1 hp
    refine ⟨⟨∑ i, slP w (δ i) p, Submodule.sum_mem _ fun i _ => mem_degLT_iff.2 (natDegree_slP_le _ _ _)⟩, ?_⟩
    funext γ
    obtain ⟨π, g, hg⟩ := rep_exists hD hα γ
    rw [hk_apply w hD hα _ γ π g hg]
    simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.pi_apply, LinearMap.sub_apply,
      LinearMap.id_apply, map_sub, Finset.sum_sub_distrib, map_sum]
    have hs := Equiv.sum_comp π (fun j => slP w (δ j) p)
    rw [hs, sub_left_inj]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [polySlash_comp _ _ _ _ hp', polySlash_comp _ _ _ _ hp', hg]
  · intro z
    funext γ
    simp only [cj, hk, LinearMap.pi_apply]
    split_ifs with h
    · simp only [LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.proj_apply, Polynomial.map_sum, polySlash_map]
      rfl
    · simp
end GlobalTheory.HeckeFamilyMatrices.HkC
