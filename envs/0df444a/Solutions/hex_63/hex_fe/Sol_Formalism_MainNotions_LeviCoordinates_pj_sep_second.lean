-- Prove2me | solution 1 for Formalism.MainNotions.LeviCoordinates.pj_sep_second
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:27:08.242585+00:00
-- url     : https://prove2.me/submissions/f0c08315-0a61-450e-a6ad-6771e3673d31

import Definitions.hex_b0.hex_11.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_PjFdegAllPos
import Definitions.hex_1d.hex_0c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_LeftTranslateSet
import Theorems.hex_65.hex_98.Thm_Formalism_MainNotions_LeviCoordinates_pj_sep_T_open
import Theorems.hex_94.hex_62.Thm_Formalism_MainNotions_LeviCoordinates_pj_sep_cover
import Theorems.hex_6c.hex_de.Thm_Formalism_MainNotions_LeviCoordinates_pj_sep_nbhd
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_59.hex_11.Thm_Formalism_NormUnitaryCountingLemmas_ShearCoefficients_CoeffHom_mul
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory TopologicalSpace
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
namespace Formalism.MainNotions.LeviCoordinates
theorem _root_.solution (μ : Measure G) [μ.IsMulLeftInvariant] [μ.IsOpenPosMeasure] [SFinite μ] (U : ℕ → Set G)
    (hUo : ∀ n, IsOpen (U n)) (hU1 : ∀ n, (1 : G) ∈ U n) (hUb : ∀ V ∈ nhds (1 : G), ∃ n, U n ⊆ V) :
    SecondCountableTopology G := by
  choose S hSc hS using fun n => pj_sep_cover μ (U n) (hUo n) (hU1 n)
  set B : Set (Set G) := ⋃ n, ⋃ m, (fun x => leftTranslateSet (U m) x) '' (S n) with hB
  have hBc : B.Countable := Set.countable_iUnion fun n => Set.countable_iUnion fun m => (hSc n).image _
  refine IsTopologicalBasis.secondCountableTopology (b := B) ?_ hBc
  refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
  · intro u hu
    simp only [hB, Set.mem_iUnion, Set.mem_image] at hu
    obtain ⟨n, m, x, -, rfl⟩ := hu
    exact pj_sep_T_open (hUo m) x
  · intro y O hy hO
    have hV : (fun z => y * z) ⁻¹' O ∈ nhds (1 : G) :=
      (hO.preimage (continuous_const.mul continuous_id)).mem_nhds (by simpa using hy)
    obtain ⟨m, hm⟩ := pj_sep_nbhd U hUb _ hV
    have hV2 : (fun z : G => z⁻¹) ⁻¹' (U m) ∈ nhds (1 : G) :=
      ((hUo m).preimage continuous_inv).mem_nhds (by simpa using hU1 m)
    obtain ⟨n, hn⟩ := pj_sep_nbhd U hUb _ hV2
    obtain ⟨x, hx, a, ha, b, hb, hab⟩ := hS n y
    have hxy : x⁻¹ * y ∈ U m := by
      have h1 := (hn a ha b hb).1
      have h2 : (a * b⁻¹)⁻¹ = x⁻¹ * y := by
        have : y = x * b * a⁻¹ := by rw [← hab]; group
        rw [this]; group
      have h3 : (a * b⁻¹)⁻¹ ∈ U m := h1
      rwa [h2] at h3
    refine ⟨leftTranslateSet (U m) x, ?_, hxy, ?_⟩
    · simp only [hB, Set.mem_iUnion, Set.mem_image]
      exact ⟨n, m, x, hx, rfl⟩
    · intro z hz
      have h1 := (hm _ hxy _ hz).2
      have h2 : y * ((x⁻¹ * y)⁻¹ * (x⁻¹ * z)) = z := by group
      have h3 : y * ((x⁻¹ * y)⁻¹ * (x⁻¹ * z)) ∈ O := h1
      rwa [h2] at h3
end Formalism.MainNotions.LeviCoordinates
