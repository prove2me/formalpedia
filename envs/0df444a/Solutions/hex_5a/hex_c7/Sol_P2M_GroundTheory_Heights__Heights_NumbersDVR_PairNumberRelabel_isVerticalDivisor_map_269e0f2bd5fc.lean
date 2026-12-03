-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_isVerticalDivisor_map_269e0f2bd5fc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:34:55.89323+00:00
-- url     : https://prove2.me/submissions/d7da98f8-4578-4f6f-a77c-e2255a5c2d85

import Mathlib
import Definitions.hex_f7.hex_ef.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsPairNumberRelabel
import Definitions.hex_7a.hex_37.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_IntNumRelabel
import Definitions.hex_b0.hex_7e.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PRenameMultiHomog
import Definitions.hex_b5.hex_d2.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PRenameMultiProjPrime
import Definitions.hex_ad.hex_b0.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PExistsUniqueRelabel
import Definitions.hex_f5.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairNumberRelabel
import Theorems.hex_fe.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_ren_apply_85b054347a53
import Theorems.hex_b8.hex_4c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_rename_mem_map_iff_df39c23ac3ea
import Theorems.hex_e4.hex_12.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_idealEquiv_apply_ed453f3bd221
import Theorems.hex_f6.hex_63.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_isRelevant_map_iff_bbef0f1ec389
import Theorems.hex_ca.hex_49.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_ratDiv_map_1d4220fd8eb5
import Theorems.hex_78.hex_fa.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_PairNumberRelabel_isMultiHomog_rename_50c94d286de0
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_35.hex_29.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_isMultiHomog_rename_fd9a6cb3fd55
import Theorems.hex_37.hex_7a.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_idealEquiv_apply_240b37bfc4da
import Theorems.hex_83.hex_72.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_isRelevant_map_iff_44c6feca16d0
import Theorems.hex_f9.hex_ac.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_ratDiv_map_64803beba3bf
import Theorems.hex_69.hex_43.Thm_P2M_GroundTheory_Heights__Heights_Targets_ExistsUniqueRelabel_ren_apply_8f65176f1b12
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.NumbersDVR
open MvPolynomial
noncomputable section
open GroundTheory.Heights₂.Heights.NumbersDVR.PairNumberRelabel
variable {K₁ K₂ : Type} [DecidableEq K₁] [DecidableEq K₂] {ι₁ : K₁ → Type} {ι₂ : K₂ → Type}
  {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
  (e : K₁ ≃ K₂) (σ : (Σ k, ι₁ k) ≃ (Σ k, ι₂ k))
omit [IsDomain O] [IsDiscreteValuationRing O]
namespace GroundTheory.Heights₂.Heights.NumbersDVR.PairNumberRelabel
theorem _root_.solution (hσ : ∀ v, (σ v).1 = e v.1) (P : Ideal (MRing ι₁ O)) (ϖ : O)
    (b : K₂ → ℤ) (f g : MRing ι₁ O) (h : IsVerticalDivisor P ϖ (b ∘ e) f g) :
    IsVerticalDivisor (P.map (ren (R := O) σ : MRing ι₁ O →+* MRing ι₂ O)) ϖ b (rename σ f)
      (rename σ g) := by
  obtain ⟨⟨bf, bg, hf, hg, hb⟩, hfP, hgP, hv, hu⟩ := h
  refine ⟨⟨bf ∘ e.symm, bg ∘ e.symm, isMultiHomog_rename e σ hσ hf, isMultiHomog_rename e σ hσ hg,
    ?_⟩, fun h => hfP ((rename_mem_map_iff σ P f).1 h),
    fun h => hgP ((rename_mem_map_iff σ P g).1 h), ?_, ?_⟩
  · funext k
    have := congrFun hb (e.symm k)
    simpa using this
  · intro W' hW'
    obtain ⟨W, rfl⟩ := (idealEquiv (R := O) σ).surjective W'
    rw [idealEquiv_apply] at hW' ⊢
    rw [ratDiv_map σ e hσ] at hW'
    rw [← rename_C σ ϖ]
    exact Ideal.mem_map_of_mem _ (hv W hW')
  · intro W' hW'p hPW' hrel hϖ
    set W := W'.comap (ren (R := O) σ : MRing ι₁ O →+* MRing ι₂ O) with hWdef
    have hWW' : W.map (ren (R := O) σ : MRing ι₁ O →+* MRing ι₂ O) = W' :=
      Ideal.map_comap_of_surjective _ (ren (R := O) σ).surjective W'
    have hWp : W.IsPrime := Ideal.comap_isPrime _ _
    have hPW : P ≤ W := Ideal.map_le_iff_le_comap.1 hPW'
    have hWrel : IsRelevant W := by
      rw [← isRelevant_map_iff σ e hσ W, hWW']
      exact hrel
    have hϖW : (C ϖ : MRing ι₁ O) ∉ W := by
      intro hm
      apply hϖ
      rw [← hWW', ← rename_C σ ϖ]
      exact Ideal.mem_map_of_mem _ hm
    obtain ⟨u, v, hu', hv', huv⟩ := hu W hWp hPW hWrel hϖW
    refine ⟨rename σ u, rename σ v, fun hm => hu' ?_, fun hm => hv' ?_, ?_⟩
    · rw [← hWW'] at hm
      exact (rename_mem_map_iff σ W u).1 hm
    · rw [← hWW'] at hm
      exact (rename_mem_map_iff σ W v).1 hm
    · have := Ideal.mem_map_of_mem (ren (R := O) σ : MRing ι₁ O →+* MRing ι₂ O) huv
      simpa only [map_sub, map_mul, RingEquiv.coe_toRingHom, ren_apply] using this
end GroundTheory.Heights₂.Heights.NumbersDVR.PairNumberRelabel
