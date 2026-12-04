-- Prove2me | solution 1 for GlobalTheory.FlagBase.SiegelStep.latMean_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:07:18.042706+00:00
-- url     : https://prove2.me/submissions/f53641d4-6fe7-4aab-be8c-fea0e389ce55

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_32.hex_0a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlVolEqTsumSlabVol
import Definitions.hex_33.hex_04.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TranslatedLatticeAtInfinityFullCovolumeDualStatement
import Definitions.hex_a4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableTranslatedLatticeFunctionsStatement
import Definitions.hex_92.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsScalarStableLatticeAutomorphismFundamentalStatement
import Definitions.hex_46.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeClassMeanCovolumeFunctionStatement
import Definitions.hex_4e.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeClassMeanTraceFormDualLatticeStatement
import Definitions.hex_5a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PoissonSummationInfinitePlaceGaussianLatticeStatement
import Definitions.hex_b4.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeClassMeanSumNonzeroUnfoldStatement
import Definitions.hex_83.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlNormOneAdelicQuotientVolumeSiegelStep
import Theorems.hex_d4.hex_7c.Thm_GlobalTheory_FlagBase_SiegelStep_measurable_detNorm
import Theorems.hex_16.hex_46.Thm_GlobalTheory_FlagBase_SiegelStep_ae_detNorm_pos
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b6.hex_8b.Thm_GlobalTheory_DetSlab_measurable_detNorm
import Theorems.hex_04.hex_06.Thm_GlobalTheory_FirstColumnCoord_blk_ss
import Theorems.hex_87.hex_3f.Thm_GlobalTheory_FirstColumnCoord_blk_sz
import Theorems.hex_c2.hex_58.Thm_GlobalTheory_FirstColumnCoord_blk_zs
import Theorems.hex_1f.hex_10.Thm_GlobalTheory_FirstColumnCoord_firstColumnBlockMatrix_apply_zero_zero
import Theorems.hex_fc.hex_ec.Thm_GlobalTheory_FlagBase_MeanCov_ae_detNorm_pos
import Theorems.hex_11.hex_ba.Thm_GlobalTheory_FlagBase_MeanCov_measurable_detNorm
import Theorems.hex_d5.hex_8f.Thm_GlobalTheory_FlagBase_Test_latAt_aut_mul
import Theorems.hex_5d.hex_9b.Thm_GlobalTheory_LatDom_measurable_detNorm
import Theorems.hex_dc.hex_34.Thm_GlobalTheory_LatMeasurable_measurable_detNorm
import Theorems.hex_73.hex_b7.Thm_GlobalTheory_OrbitTerm_measurable_detNorm
import Theorems.hex_c4.hex_08.Thm_GlobalTheory_T_exists_scalarStable_latticeAutomorphismFundamentalDomain
import Theorems.hex_6b.hex_42.Thm_GlobalTheory_mem_prodLpLattice
import Theorems.hex_4a.hex_de.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
import Theorems.hex_23.hex_10.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
import Theorems.hex_5e.hex_7e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
import Theorems.hex_cd.hex_a5.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
import Theorems.hex_b6.hex_ed.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
import Theorems.hex_69.hex_0e.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
import Theorems.hex_71.hex_6c.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
import Theorems.hex_b7.hex_d0.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
import Theorems.hex_e9.hex_ef.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
import Theorems.hex_3c.hex_4d.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
import Theorems.hex_a7.hex_79.Thm_P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
attribute [local simp] GlobalTheory.FirstColumnCoord.blk_ss
attribute [local simp] GlobalTheory.FirstColumnCoord.blk_sz
attribute [local simp] GlobalTheory.FirstColumnCoord.blk_zs
attribute [local simp] GlobalTheory.FirstColumnCoord.firstColumnBlockMatrix_apply_zero_zero
attribute [local simp] GlobalTheory.mem_prodLpLattice
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_e_cd4c86133218
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_f_95382bea84da
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_k_8a59f7856bba
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_m_92f5719d2794
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_n_ddfb24727e1c
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_order_e93fa31b6760
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_r_6b0f69a7b59a
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_rankComplement_9cb33f905537
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_t_ec1b9c4ed304
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_vertexCount_b44560ac9584
attribute [local simp] P2M_Formalism_BasicNotions_Examples__exampleRanks_wittIndex_e86ea14fff7c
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
open GlobalTheory GlobalTheory.FlagBase GlobalTheory.FlagBase.SiegelStep
variable (E : Type) [Field E] [NumberField E] (j : ℕ)
namespace GlobalTheory.FlagBase.SiegelStep
theorem _root_.solution (hE : IsTotallyComplex E) (hj : 1 ≤ j) {F G : Submodule ℤ (VecInf E j) → ENNReal}
    (hF : ∀ Λ : Submodule (𝓞 E) (Fin j → E), Submodule.IsLattice E Λ →
      Measurable (fun g : MatInf E j => {g | 0 < detNorm E j g}.indicator (fun g => F (latAt E j Λ g)) g))
    (hG : ∀ Λ : Submodule (𝓞 E) (Fin j → E), Submodule.IsLattice E Λ →
      Measurable (fun g : MatInf E j => {g | 0 < detNorm E j g}.indicator (fun g => G (latAt E j Λ g)) g)) :
    latMean E j (fun L => F L + G L) = latMean E j F + latMean E j G := by
  unfold latMean
  rw [← ENNReal.tsum_add]
  refine tsum_congr fun c => ?_
  obtain ⟨Λ, hΛ⟩ := Quot.out c
  obtain ⟨D, hD, hDP, -, -, H⟩ := GlobalTheory.T.exists_scalarStable_latticeAutomorphismFundamentalDomain E hE j Λ hΛ
  have hP : MeasurableSet {g | 0 < detNorm E j g} := measurableSet_lt measurable_const (measurable_detNorm E j)
  rw [Measure.restrict_eq_self_of_ae_mem (s := {g | 0 < detNorm E j g}) (ae_detNorm_pos E j hj)] at H
  have hinv : ∀ γ ∈ autGL E j Λ, ∀ g ∈ {g | 0 < detNorm E j g}, γ * g ∈ {g | 0 < detNorm E j g} := by
    rintro γ ⟨c, -, hc⟩ g hg
    simp only [Set.mem_setOf_eq, detNorm] at hg ⊢
    refine Finset.prod_pos fun w _ => ?_
    have h1 : Matrix.of ((γ * g) w) = (c : Matrix (Fin j) (Fin j) E).map w.embedding * Matrix.of (g w) := by
      have : Matrix.of (γ w) = (c : Matrix (Fin j) (Fin j) E).map w.embedding := by
        ext a b; exact hc w a b
      rw [← this]; rfl
    have h3 : IsUnit ((c : Matrix (Fin j) (Fin j) E).map w.embedding).det := by
      have := (IsUnit.mk0 _ (Matrix.GeneralLinearGroup.det_ne_zero c)).map w.embedding
      rwa [RingHom.map_det] at this
    have h4 : ‖(Matrix.of (g w)).det‖ ^ 2 ≠ 0 := Finset.prod_ne_zero_iff.1 hg.ne' w (Finset.mem_univ w)
    have h5 : (Matrix.of (g w)).det ≠ 0 := by simpa using h4
    rw [h1, Matrix.det_mul]
    exact pow_pos (norm_pos_iff.2 (mul_ne_zero h3.ne_zero h5)) 2
  have key : ∀ K : Submodule ℤ (VecInf E j) → ENNReal,
      Measurable (fun g : MatInf E j => {g | 0 < detNorm E j g}.indicator (fun g => K (latAt E j Λ g)) g) →
      covol (autGL E j Λ) ((haarGL E j).withDensity fun g => K (latAt E j Λ g)) {g | 0 < detNorm E j g} =
        ∫⁻ g in D, {g | 0 < detNorm E j g}.indicator (fun g => K (latAt E j Λ g)) g ∂(haarGL E j) := by
    intro K hK
    rw [H _ _ hK (fun γ hγ g _ => by rw [Test.latAt_aut_mul E j Λ hγ g]) hP subset_rfl hinv,
      Set.inter_eq_right.2 hDP]
    exact setLIntegral_congr_fun hD fun g hg => (Set.indicator_of_mem (hDP hg) fun g => K (latAt E j Λ g)).symm
  have hadd : (fun g : MatInf E j => {g | 0 < detNorm E j g}.indicator
      (fun g => F (latAt E j Λ g) + G (latAt E j Λ g)) g) = fun g =>
      {g | 0 < detNorm E j g}.indicator (fun g => F (latAt E j Λ g)) g +
      {g | 0 < detNorm E j g}.indicator (fun g => G (latAt E j Λ g)) g := by
    funext g
    by_cases hg : g ∈ {g | 0 < detNorm E j g} <;> simp [hg]
  dsimp only
  rw [key F (hF Λ hΛ), key G (hG Λ hΛ), key (fun L => F L + G L) (by rw [hadd]; exact (hF Λ hΛ).add (hG Λ hΛ)),
    hadd, lintegral_add_left (hF Λ hΛ)]
end GlobalTheory.FlagBase.SiegelStep
