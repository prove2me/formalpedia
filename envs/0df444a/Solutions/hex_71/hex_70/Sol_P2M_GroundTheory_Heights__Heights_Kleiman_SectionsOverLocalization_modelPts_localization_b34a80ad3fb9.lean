-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_modelPts_localization_b34a80ad3fb9
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:21:33.606439+00:00
-- url     : https://prove2.me/submissions/582c225f-be00-444b-8cd7-44e998265e07

import Mathlib
import Definitions.hex_f7.hex_69.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraRest
import Definitions.hex_76.hex_e5.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsMulMemAdjoinOfIsLocalization
import Definitions.hex_fd.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsAmpleBaseLocalizationEq
import Definitions.hex_72.hex_51.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_PModelWithBaseLoc
import Theorems.hex_a2.hex_8c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_not_mem_of_inv_mem_locIn_1749571404ff
import Theorems.hex_26.hex_30.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_algebraMap_not_mem_prime_9ad8cad6ef0f
import Theorems.hex_ce.hex_b5.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_comap_inclHom_49d7e3aa0ac8
import Theorems.hex_b7.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_isLocalization_inclHom_d57d1f9cdc04
import Theorems.hex_52.hex_3e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_chartRingOver_le_86300bb3dec1
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_e6.hex_a1.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_mul_mem_adjoin_of_isLocalization_90812ce5944c
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Kleiman2 (locIn modelPts)
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
  {S' : Type} [CommRing S'] [Algebra S S'] [Algebra S' Ω] [IsScalarTower S S' Ω]
  (M : Submonoid S) [IsLocalization M S']
variable {K : Type} {ι : K → Type}
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution (y : (Σ k, ι k) → Ω) :
    modelPts S' y = {z | z ∈ modelPts S y ∧ ∀ m ∈ M, (algebraMap S Ω m)⁻¹ ∈ z} := by
  ext z
  have hden : ∀ c, ∀ a ∈ chartRingOver S' y c, ∃ m ∈ M, algebraMap S Ω m * a ∈ chartRingOver S y c :=
    fun c a ha => exists_mul_mem_adjoin_of_isLocalization (S' := S') M _ ha
  constructor
  · rintro ⟨c, hc, p', hp', rfl⟩
    refine ⟨⟨c, hc, p'.comap (inclHom _ _ (chartRingOver_le (S := S) (S' := S') y c)), by have := hp'; infer_instance,
      locIn_comap_inclHom M _ _ _ (hden c) p' hp'⟩, fun m hm => ?_⟩
    obtain ⟨hne, hmem, hinv⟩ := algebraMap_mem_units M hm (chartRingOver S' y c)
    exact Subring.subset_closure ⟨1, ⟨_, hmem⟩, algebraMap_not_mem_prime M hm _ p' hp', by simp⟩
  · rintro ⟨⟨c, hc, p, hp, rfl⟩, hM⟩
    let _ := (inclHom _ _ (chartRingOver_le (S := S) (S' := S') y c)).toAlgebra
    have := isLocalization_inclHom M _ _ (chartRingOver_le (S := S) (S' := S') y c) (hden c)
    have hd : Disjoint ((M.map (algebraMap S (chartRingOver S y c)) : Submonoid (chartRingOver S y c)) :
        Set (chartRingOver S y c)) (p : Set (chartRingOver S y c)) := by
      rw [Set.disjoint_left]
      rintro _ ⟨m, hm, rfl⟩ hmp
      exact not_mem_of_inv_mem_locIn _ p hp _ (algebraMap_mem_units M hm (chartRingOver S' y c)).1
        (hM m hm) hmp
    have hp' := IsLocalization.isPrime_of_isPrime_disjoint
      (M.map (algebraMap S (chartRingOver S y c))) (chartRingOver S' y c) p hp hd
    refine ⟨c, hc, _, hp', ?_⟩
    rw [locIn_comap_inclHom M _ _ _ (hden c) _ hp']
    congr 1
    exact (IsLocalization.under_map_of_isPrime_disjoint
      (M.map (algebraMap S (chartRingOver S y c))) (chartRingOver S' y c) hp hd).symm
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
