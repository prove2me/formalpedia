-- Prove2me | solution 1 for GlobalTheory.OmegaFrobenius.omegaDensity_of_hasDens
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T04:14:59.42375+00:00
-- url     : https://prove2.me/submissions/45c85db6-5f91-44b8-851a-0485af2a0240

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_71.hex_8c.Def_Formalism_HermitianCurvature_WeylElementCommutesLevelOne
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_74.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DensityInChartStatement
import Definitions.hex_13.hex_db.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUniqueHaarDensityAtIdentityStatement
import Definitions.hex_1a.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HaarUpqHasOmegaDensity
import Definitions.hex_21.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaDensityUpqUniqueAndSmul
import Definitions.hex_ac.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsOmegaLebesgueMeasure
import Definitions.hex_ac.hex_22.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousMatExp
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_50.hex_56.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousGrpHom
import Definitions.hex_93.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasDensityAtIdentityLieAlgebraOfOmegaDensity
import Theorems.hex_4b.hex_cf.Thm_GlobalTheory_OmegaFrobenius_isMatGroup_UH
import Theorems.hex_a7.hex_73.Thm_GlobalTheory_OmegaFrobenius_unrealify_coord
import Theorems.hex_8c.hex_5e.Thm_GlobalTheory_OmegaFrobenius_isOmegaLeb_frobenius
import Theorems.hex_ca.hex_99.Thm_GlobalTheory_OmegaFrobenius_submatrix_inj
import Theorems.hex_1c.hex_50.Thm_GlobalTheory_OmegaFrobenius_isClosedEmbedding_emb
import Theorems.hex_b0.hex_2a.Thm_GlobalTheory_OmegaFrobenius_submatrix_mem_UH
import Theorems.hex_96.hex_fb.Thm_GlobalTheory_OmegaFrobenius_isHaarOnM_map
import Theorems.hex_bf.hex_51.Thm_GlobalTheory_OmegaFrobenius_hasStrictFDerivAt_entry
import Theorems.hex_9f.hex_d7.Thm_Formalism_FourierDecayAlt_P_Mx2_form
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_c6.hex_87.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_smul
import Theorems.hex_1d.hex_a0.Thm_Formalism_FourierDecayAlt_P_RankOneEmbeddings_In_key
import Theorems.hex_f2.hex_ab.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e2.hex_d0.Thm_GlobalTheory_CompactDualSwap_exp_submatrix
import Theorems.hex_67.hex_a7.Thm_GlobalTheory_T_tendsto_measure_image_ball_div_volume
import Theorems.hex_1e.hex_18.Thm_GlobalTheory_UpqTopology_jpq_sq
import Theorems.hex_9c.hex_51.Thm_GlobalTheory_UpqTopology_upq_lcsc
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


section
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
namespace GlobalTheory.OmegaFrobenius
open Formalism.BasicNotions (lieU UpqT entries IsOmegaLeb ballU OmegaDensity)
variable {n P Q : ℕ}
private theorem norm_toL1_eq_sum_norm_entries (X : lieU P Q) :
    ‖GlobalTheory.HaarDensityUpq.toL1 P Q X‖ = ∑ i, ∑ j, ‖(X : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ) i j‖ := by
  rw [PiLp.norm_eq_of_L1, Fintype.sum_prod_type]
  rfl
end GlobalTheory.OmegaFrobenius
end
end

set_option autoImplicit false
open MeasureTheory Matrix Filter Topology Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.OmegaFrobenius
open Formalism.BasicNotions (lieU UpqT entries IsOmegaLeb ballU OmegaDensity)
variable {n P Q : ℕ}
namespace GlobalTheory.OmegaFrobenius
theorem _root_.solution (e : Fin P ⊕ Fin Q ≃ Fin n) (μ : Measure (UpqT P Q)) [μ.IsHaarMeasure]
    (c : ℝ≥0∞) (hc : HasDens (UH (form e)) (μ.map (emb e)) c) : OmegaDensity μ c := by
  have : BorelSpace (lieU P Q) := ⟨rfl⟩
  have hl := GlobalTheory.UpqTopology.upq_lcsc P Q
  have := hl.1
  have := hl.2.1
  have := hl.2.2.1
  have := hl.2.2.2.1
  have := hl.2.2.2.2.1
  have hme : MeasurableEmbedding (emb e) := (isClosedEmbedding_emb e).measurableEmbedding
  have hLme : MeasurableEmbedding (lieCoord e).symm := (lieCoord e).symm.toHomeomorph.measurableEmbedding
  letI := GlobalTheory.HaarDensityUpq.sumNorm P Q
  letI : NormedSpace ℝ (lieU P Q) := ⟨fun a X => by
    show ‖GlobalTheory.HaarDensityUpq.toL1 P Q (a • X)‖ ≤ ‖a‖ * ‖GlobalTheory.HaarDensityUpq.toL1 P Q X‖
    rw [map_smul]
    exact norm_smul_le a _⟩
  have hball : ∀ r : ℝ, Metric.ball (0 : lieU P Q) r = ballU P Q r := by
    intro r
    ext X
    rw [mem_ball_zero_iff]
    show ‖GlobalTheory.HaarDensityUpq.toL1 P Q X‖ < r ↔ ∑ i, ∑ j, ‖(X : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ) i j‖ < r
    rw [norm_toL1_eq_sum_norm_entries]
  let Φ : lieU P Q → Matrix (Fin n) (Fin n) ℂ := fun X =>
    (NormedSpace.exp (X : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ)).submatrix e.symm e.symm
  have hΦ0 : Φ 0 = 1 := by simp [Φ]
  have hΦS : ∀ᶠ x in 𝓝 (0 : lieU P Q), Φ x ∈ UH (form e) := Filter.Eventually.of_forall fun X =>
    (submatrix_mem_UH e _).2 (GlobalTheory.UpqExpChart.exp_unitary (GlobalTheory.UpqExpChart.jpq_sq P Q) X.2)
  have hder : ∀ i j, ∃ D : lieU P Q →L[ℝ] ℂ, HasStrictFDerivAt (fun x => Φ x i j) D 0 ∧
      ∀ v, D v = unrealify ((lieCoord e v : lieE (UH (form e))) : EuclideanSpace ℝ (Fin n × Fin n × Bool)) i j := by
    intro i j
    let T : lieU P Q →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ :=
      { toFun := fun X => (X : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ).submatrix e.symm e.symm
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    obtain ⟨D, hD, hDv⟩ := hasStrictFDerivAt_entry T i j
    refine ⟨D, ?_, fun v => ?_⟩
    · have hf : (fun x => Φ x i j) = fun x => NormedSpace.exp (T x) i j := by
        funext x
        show (NormedSpace.exp (x : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ)).submatrix e.symm e.symm i j =
          NormedSpace.exp ((x : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ).submatrix e.symm e.symm) i j
        rw [GlobalTheory.CompactDualSwap.exp_submatrix]
      rw [hf]
      exact hD
    · rw [hDv, coe_lieCoord, unrealify_coord]
      rfl
  have key := GlobalTheory.T.tendsto_measure_image_ball_div_volume n (UH (form e)) (μ.map (emb e)) c (isMatGroup_UH _ (form_sq e)) (isHaarOnM_map e μ) hc
    (lieU P Q) Φ (lieCoord e) hΦ0 hΦS hder
  refine ⟨_, isOmegaLeb_frobenius e, key.congr fun r => ?_⟩
  rw [hball r]
  congr 1
  · rw [hme.map_apply]
    congr 1
    ext g
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨X, hX, h⟩
      exact ⟨X, hX, (submatrix_inj e (X := NormedSpace.exp (X : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ))
        (Y := UpqT.mat g) h).symm⟩
    · rintro ⟨X, hX, h⟩
      refine ⟨X, hX, ?_⟩
      show (NormedSpace.exp (X : Matrix (Fin P ⊕ Fin Q) (Fin P ⊕ Fin Q) ℂ)).submatrix e.symm e.symm =
        (UpqT.mat g).submatrix e.symm e.symm
      rw [h]
  · rw [hLme.map_apply]
    congr 1
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      simpa using hy
    · intro hx
      exact ⟨(lieCoord e).symm x, hx, (lieCoord e).apply_symm_apply x⟩
end GlobalTheory.OmegaFrobenius
