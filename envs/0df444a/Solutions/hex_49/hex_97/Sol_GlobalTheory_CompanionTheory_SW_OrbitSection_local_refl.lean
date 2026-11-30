-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.OrbitSection.local_refl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:21:04.085592+00:00
-- url     : https://prove2.me/submissions/f014fbc6-56b5-4694-b8a1-bd1d5abebcb5

import Mathlib
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_b4.hex_44.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorInvolutionAlgebraPropertiesStatement
import Definitions.hex_fe.hex_a5.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_UnitsOpenEmbeddingLocalTensorStatement
import Definitions.hex_1f.hex_61.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_AdelicUnitaryGroupLocallyCompactStatement
import Definitions.hex_0f.hex_29.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_TensorLocallyCompactRingStatement
import Definitions.hex_db.hex_3b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_WittExtensionArtinianRingStatement
import Definitions.hex_f5.hex_61.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_RankOneGramMeasurableSection
import Theorems.hex_54.hex_34.Thm_GlobalTheory_CompanionTheory_SW_OrbitSection_refl_facts
import Theorems.hex_b8.hex_94.Thm_GlobalTheory_CompanionTheory_SW_OrbitSection_hform_neg_neg
import Theorems.hex_fc.hex_c6.Thm_GlobalTheory_CompanionTheory_SW_OrbitSection_hform_neg_right
import Theorems.hex_75.hex_8d.Thm_GlobalTheory_CompanionTheory_SW_OrbitSection_reflM_cont
import Theorems.hex_dd.hex_5f.Thm_GlobalTheory_CompanionTheory_SW_OrbitSection_continuousAt_ringInverse
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.OrbitSection
variable {K : Type} [CommRing K] {n : Type} [Fintype n] [DecidableEq n]
namespace GlobalTheory.CompanionTheory.SW.OrbitSection
theorem _root_.solution [TopologicalSpace K] [IsTopologicalRing K] (τ : K →+* K) (hτc : Continuous τ)
    (hτ : ∀ a, τ (τ a) = a) (J : Matrix n n K) (hJ : ∀ i j, τ (J j i) = J i j)
    (hU : IsOpenEmbedding (Units.val : Kˣ → K)) (h2 : IsUnit (2 : K)) (u : n → K)
    (hu : IsUnit (hform τ J u u)) :
    ∃ U : Set (n → K), IsOpen U ∧ u ∈ U ∧
      ∃ t : {v : n → K // v ∈ U ∧ hform τ J v v = hform τ J u u} → UJ τ J, Continuous t ∧
        ∀ v, (((t v : UJ τ J) : GL n K) : Matrix n n K).mulVec (-u) = v.1 := by
  have hneg := hform_neg_neg τ J u
  let cf : (n → K) → K := fun v => hform τ J (-u) (-u) - hform τ J v (-u)
  have hcf : Continuous cf := by
    refine continuous_const.sub ?_
    simp only [hform]
    exact continuous_finset_sum _ fun i _ => continuous_finset_sum _ fun j _ =>
      ((hτc.comp (continuous_apply i)).mul continuous_const).mul continuous_const
  have hopen : IsOpen {a : K | IsUnit a} := by
    have : {a : K | IsUnit a} = Set.range (Units.val : Kˣ → K) := by
      ext a; exact Iff.rfl
    rw [this]; exact hU.isOpen_range
  have hmem : cf u = 2 * hform τ J u u := by
    simp only [cf, hform_neg_right, hneg]; ring
  have hfacts : ∀ v : {v : n → K // v ∈ cf ⁻¹' {a : K | IsUnit a} ∧ hform τ J v v = hform τ J u u}, _ :=
    fun v => refl_facts τ hτ J hJ (-u) v.1 (by rw [hneg]; exact v.2.2) (Ring.inverse (cf v.1))
      (Ring.mul_inverse_cancel _ v.2.1)
  refine ⟨cf ⁻¹' {a : K | IsUnit a}, hopen.preimage hcf, ?_,
    fun v => ⟨⟨reflM τ J (Ring.inverse (cf v.1)) (v.1 - -u),
      reflM τ J (τ (Ring.inverse (cf v.1))) (v.1 - -u), (hfacts v).1, (hfacts v).2.1⟩, (hfacts v).2.2.1⟩,
    ?_, fun v => (hfacts v).2.2.2⟩
  · show IsUnit (cf u)
    rw [hmem]; exact h2.mul hu
  · have hci : Continuous fun v : {v : n → K // v ∈ cf ⁻¹' {a : K | IsUnit a} ∧ hform τ J v v = hform τ J u u} =>
        Ring.inverse (cf v.1) :=
      continuous_iff_continuousAt.2 fun v =>
        ContinuousAt.comp (f := fun v : {v : n → K // v ∈ cf ⁻¹' {a : K | IsUnit a} ∧ hform τ J v v = hform τ J u u} => cf v.1)
          (continuousAt_ringInverse hU v.2.1) (hcf.comp continuous_subtype_val).continuousAt
    have hd : Continuous fun v : {v : n → K // v ∈ cf ⁻¹' {a : K | IsUnit a} ∧ hform τ J v v = hform τ J u u} =>
        v.1 - -u := continuous_subtype_val.sub continuous_const
    refine Continuous.subtype_mk (Units.continuous_iff.2 ⟨?_, ?_⟩) _
    · exact reflM_cont τ hτc J hci hd
    · exact reflM_cont τ hτc J (hτc.comp hci) hd
end GlobalTheory.CompanionTheory.SW.OrbitSection
