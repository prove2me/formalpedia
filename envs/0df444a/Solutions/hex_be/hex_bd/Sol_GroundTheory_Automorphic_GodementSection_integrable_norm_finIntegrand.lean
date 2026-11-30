-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementSection.integrable_norm_finIntegrand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T10:49:29.971001+00:00
-- url     : https://prove2.me/submissions/f98f2673-710c-4f88-9942-2bec4b3361c1

import Mathlib
import Definitions.hex_10.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GodementSection
import Definitions.hex_87.hex_5c.Def_GroundTheory_GlobalFields_TateThesis_HeckeCharRayClass
import Definitions.hex_06.hex_2d.Def_GroundTheory_AutomorphicForms_GL2_GodementSectionSplit
import Theorems.hex_85.hex_ec.Thm_GroundTheory_Automorphic_GodementSection_finMod_pos
import Theorems.hex_5c.hex_b0.Thm_GroundTheory_Automorphic_GodementSection_finSlice_mem
import Theorems.hex_02.hex_95.Thm_GroundTheory_Automorphic_GodementSection_finMod_eq
import Theorems.hex_92.hex_01.Thm_GroundTheory_Automorphic_GodementSection_continuous_finMod
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_59.hex_b7.Thm_GroundTheory_Global_exists_subset_idealFiniteAdeles
import Theorems.hex_5a.hex_4c.Thm_GroundTheory_Global_finiteZetaBound_nonneg
import Theorems.hex_07.hex_5b.Thm_GroundTheory_Global_integrable_finiteZetaBound


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology NumberField.mixedEmbedding
open scoped NumberField.AdeleRing SchwartzMap Classical
open GroundTheory GroundTheory.Automorphic GroundTheory.Automorphic.GodementSection
open GroundTheory.Global GroundTheory.Automorphic.Adele2 IdeleGroup
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
namespace GroundTheory.Automorphic.GodementSection
theorem _root_.solution {Φ : (Fin 2 → FiniteAdeleRing (𝓞 K) K) → ℂ}
    (hΦ : Φ ∈ finiteSchwartzBruhat2 K) (g : GL (Fin 2) (FiniteAdeleRing (𝓞 K) K)) {σ : ℝ}
    (hσ : 1 < σ) :
    Integrable (fun b : (FiniteAdeleRing (𝓞 K) K)ˣ ↦
      ‖Φ (![0, (b : FiniteAdeleRing (𝓞 K) K)] ᵥ*
        (g : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K)))‖ * finMod b ^ σ)
      (finiteIdeleMeasure K) := by
  set h : FiniteAdeleRing (𝓞 K) K → ℂ := fun b ↦
    Φ (![0, b] ᵥ* (g : Matrix (Fin 2) (Fin 2) (FiniteAdeleRing (𝓞 K) K))) with hh
  have hmem : h ∈ finiteSchwartzBruhat K := finSlice_mem hΦ g
  obtain ⟨M, hM⟩ := hmem.1.continuous.bounded_above_of_compact_support hmem.2
  obtain ⟨L, hL⟩ := exists_subset_idealFiniteAdeles hmem.2
  have hcont : Continuous fun b : (FiniteAdeleRing (𝓞 K) K)ˣ ↦ ‖h b‖ * finMod b ^ σ :=
    (hmem.1.continuous.comp Units.continuous_val).norm.mul
      (continuous_finMod.rpow_const fun b ↦ Or.inl (finMod_pos b).ne')
  refine ((integrable_finiteZetaBound L hσ).const_mul (max M 0)).mono'
    hcont.aestronglyMeasurable (Eventually.of_forall fun b ↦ ?_)
  have hpow : 0 ≤ finMod b ^ σ := (Real.rpow_pos_of_pos (finMod_pos b) σ).le
  rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) hpow)]
  by_cases hb : (b : FiniteAdeleRing (𝓞 K) K) ∈ idealFiniteAdeles L
  · have hfz : finiteZetaBound L σ b = finMod b ^ σ := by
      rw [finiteZetaBound, if_pos hb, finMod_eq]
    rw [hfz]
    exact mul_le_mul_of_nonneg_right ((hM _).trans (le_max_left _ _)) hpow
  · have h0 : h b = 0 := by
      by_contra hne
      exact hb (hL (subset_tsupport h hne))
    change ‖h b‖ * _ ≤ _
    rw [h0, norm_zero, zero_mul]
    exact mul_nonneg (le_max_right _ _) (finiteZetaBound_nonneg _ _ _)
end GroundTheory.Automorphic.GodementSection
