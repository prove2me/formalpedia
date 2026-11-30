-- Prove2me | solution 1 for GlobalTheory.GaugeQuot.gauge_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T05:57:45.073764+00:00
-- url     : https://prove2.me/submissions/2a59f97c-3f3d-4590-ae14-969fffc27bf0

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_6d.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CdScaleIsTrueScale
import Definitions.hex_26.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GaugeUnfold
import Definitions.hex_b9.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ContinuousGaussSp
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasurePreservingGlue
import Definitions.hex_fb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadric
import Definitions.hex_aa.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariant
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_f8.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TendstoSublevelDensityProdMeasure
import Definitions.hex_0d.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianNormFibreMeasureEqPolarCoordinates
import Definitions.hex_97.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsTangentBorelSectionQuadric
import Definitions.hex_4e.hex_07.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryBlockEmbeddingOntoStabiliser
import Definitions.hex_2d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianNormFibreMeasureFiniteInvariantStatement
import Definitions.hex_f7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvariantMeasureQuadricMulHaarStabilizer
import Definitions.hex_2d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OrthogonalComplementUnitaryEmbeddingConjBlock
import Definitions.hex_fc.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaussianQuadricDensityExistsPosContinuousStatement
import Definitions.hex_5f.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HsDistSectionMulBlockStatement
import Definitions.hex_4e.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PolarSqCompareStatement
import Definitions.hex_6c.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BallVolSuccSqStatement
import Definitions.hex_1f.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralGaussianHermitianNormFibreEqDerivStatement
import Definitions.hex_04.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSignatureBlocksOfVectorAndFrameStatement
import Definitions.hex_f1.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BlockPerpEmbeddingOfDiagonalFrameStatement
import Definitions.hex_cc.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RiemannianHaarGaugeTransportBlockModelStatement
import Definitions.hex_ba.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GaugeMeasureQuotientUnitaryJVectorStabiliser
import Theorems.hex_04.hex_7d.Thm_GlobalTheory_GaugeQuot_quot_formula
import Theorems.hex_00.hex_d5.Thm_GlobalTheory_GaugeQuot_qf_comp
import Theorems.hex_7d.hex_e1.Thm_GlobalTheory_GaugeQuot_gaussSp_comp
import Theorems.hex_19.hex_e9.Thm_GlobalTheory_GaugeQuot_integral_sublevel
import Theorems.hex_29.hex_c4.Thm_GlobalTheory_GaugeQuot_act_symm
import Theorems.hex_5c.hex_ca.Thm_GlobalTheory_GaugeQuot_lintegral_map_symm
import Theorems.hex_a4.hex_3f.Thm_GlobalTheory_GaugeQuot_isHaar_map_symm
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_1e.hex_b2.Thm_GlobalTheory_CompactDualQuot_sg_ne_zero
import Theorems.hex_85.hex_80.Thm_GlobalTheory_FibrePolar_glue_none
import Theorems.hex_27.hex_24.Thm_GlobalTheory_FibrePolar_glue_some
import Theorems.hex_e2.hex_40.Thm_GlobalTheory_Inertia_negIndex_neg
import Theorems.hex_6a.hex_2f.Thm_GlobalTheory_Inertia_posIndex_neg
import Theorems.hex_7c.hex_12.Thm_GlobalTheory_Mem_Vol_Scale_Sorts_add_eq
import Theorems.hex_15.hex_04.Thm_GlobalTheory_Mem_Vol_Scale_Sorts_measurable_equiv
import Theorems.hex_2e.hex_7d.Thm_GlobalTheory_Mem_Vol_Scale_exists_sorts
import Theorems.hex_22.hex_85.Thm_GlobalTheory_PerpSort_act_symm
import Theorems.hex_66.hex_f0.Thm_GlobalTheory_QuadricSection_exists_isSection
import Theorems.hex_5a.hex_8e.Thm_GlobalTheory_RealPlaceCompare_ae_qf
import Theorems.hex_40.hex_09.Thm_GlobalTheory_RealPlaceCompare_exists_isDxDq
import Theorems.hex_e7.hex_6f.Thm_GlobalTheory_T_blockPerpEmbedding_of_diagonal_frame
import Theorems.hex_c0.hex_da.Thm_GlobalTheory_T_exists_signature_blocks_of_vector_and_frame
import Theorems.hex_e6.hex_6c.Thm_GlobalTheory_T_gaussianQuadricDensity_exists_pos_continuous
import Theorems.hex_8a.hex_f6.Thm_GlobalTheory_T_lintegral_gaussian_hermitianNormFibre_eq_deriv
import Theorems.hex_4f.hex_b0.Thm_GlobalTheory_T_riemannianHaarGauge_transport_block_model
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
attribute [local simp] GlobalTheory.FibrePolar.glue_none
attribute [local simp] GlobalTheory.FibrePolar.glue_some
attribute [local simp] GlobalTheory.Inertia.negIndex_neg
attribute [local simp] GlobalTheory.Inertia.posIndex_neg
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
open GlobalTheory GlobalTheory.GaugeQuot
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding GlobalTheory.CompactDualQuot
  GlobalTheory.Mem.Vol.Scale
open scoped ENNReal NNReal Pointwise
variable {P Q P' Q' : ℕ}
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.GaussMean
namespace GlobalTheory.GaugeQuot
theorem _root_.solution : ∀ (n : ℕ) (ε : Fin (n + 1) → Bool) (ε' : Fin n → Bool) (s : Bool) (x₀ : Fin (n + 1) → ℂ) (B : Matrix (Fin (n + 1)) (Fin n) ℂ) (j : Formalism.REAL.UJ ε' →* Formalism.REAL.UJ ε), qEps ε x₀ = GlobalTheory.GaussMean.sgn ℝ s → star x₀ ᵥ* (Formalism.REAL.Jm ε * B) = 0 → Bᴴ * Formalism.REAL.Jm ε * B = Formalism.REAL.Jm ε' → (∀ g, uMat (j g) *ᵥ x₀ = x₀ ∧ uMat (j g) * B = B * uMat g) → ∀ c c' : ℝ, IsGauge ε c → IsGauge ε' c' → ∀ b : Formalism.REAL.UJ ε → ENNReal, Measurable b → (∀ g, ENNReal.ofReal c' * ∫⁻ h, b (j h * g) ∂(Formalism.REAL.muG ε') = 1) → ENNReal.ofReal c * ∫⁻ g, ENNReal.ofReal (gauss ((uMat g)⁻¹ *ᵥ x₀)) * b g ∂(Formalism.REAL.muG ε) = ENNReal.ofReal (2 ^ (n + 1) * gaussDens ε (GlobalTheory.GaussMean.sgn ℝ s)) := by
  intro n ε ε' s x₀ B j hq hperp hB hj c c' hc hc' b hb hbint
  obtain ⟨P, Q, f, hf⟩ := GlobalTheory.Mem.Vol.Scale.exists_sorts ε
  obtain ⟨P', Q', f', hf'⟩ := GlobalTheory.Mem.Vol.Scale.exists_sorts ε'
  obtain ⟨e, he, hes⟩ := GlobalTheory.T.exists_signature_blocks_of_vector_and_frame n ε ε' s x₀ B hq hperp hB P Q P' Q' f f' hf hf'
  have hA := GlobalTheory.T.blockPerpEmbedding_of_diagonal_frame n ε ε' s x₀ B j hq hperp hB hj P Q P' Q' f f' hf hf'
  obtain ⟨hc0, hcE⟩ := GlobalTheory.T.riemannianHaarGauge_transport_block_model (n + 1) ε c P Q f hf hc
  obtain ⟨hc0', hcE'⟩ := GlobalTheory.T.riemannianHaarGauge_transport_block_model n ε' c' P' Q' f' hf' hc'
  obtain ⟨fib, hfib⟩ := GlobalTheory.RealPlaceCompare.exists_isDxDq P Q
  have hβ : sg (e none) ≠ 0 := GlobalTheory.CompactDualQuot.sg_ne_zero _
  have hx : qf (fun i => x₀ (f i)) = sg (e none) := by rw [qf_comp hf, hq, hes]
  obtain ⟨σ, hσ⟩ := GlobalTheory.QuadricSection.exists_isSection P Q _ (fun i => x₀ (f i)) hβ hx
  obtain ⟨i1, i2, i3, i4, i5, -⟩ := GlobalTheory.UpqTopology.upq_lcsc P Q
  have := i5
  have hcu : Continuous (fun k : Formalism.REAL.UJ ε => uMat k) :=
    Units.continuous_val.comp continuous_subtype_val
  have hcg : Continuous (fun k : Formalism.REAL.UJ ε => gauss (uMat k *ᵥ x₀)) := by
    unfold gauss
    refine Real.continuous_exp.comp (continuous_finsetSum _ fun i _ => ?_).neg
    exact ((continuous_apply i).comp (hcu.matrix_mulVec continuous_const)).norm.pow 2
  have huinv : ∀ k : Formalism.REAL.UJ ε, uMat k⁻¹ = (uMat k)⁻¹ := fun k => by
    rw [show uMat k⁻¹ = (((k : (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ˣ)⁻¹ :
      (Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ)ˣ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ) from rfl,
      Matrix.coe_units_inv]
  let φ : UpqT P Q → ℝ≥0∞ := fun g =>
    ENNReal.ofReal (gauss (uMat (hf.equiv g) *ᵥ x₀)) * b (hf.equiv g)⁻¹
  have hφm : Measurable φ :=
    (hcg.measurable.comp hf.measurable_equiv).ennreal_ofReal.mul
      (hb.comp (measurable_inv.comp hf.measurable_equiv))
  have hQ := quot_formula e he hfib (isHaar_map_symm hf hc0) (isHaar_map_symm hf' hc0') hcE hcE'
    hx hA hσ hφm
  have hin : ∀ᵐ y ∂(fib (sg (e none))), ∫⁻ g', φ (σ y * hf.equiv.symm (j (hf'.equiv g')))
      ∂((ENNReal.ofReal c' • Formalism.REAL.muG ε').map hf'.equiv.symm) =
        ENNReal.ofReal (gaussSp y) := by
    filter_upwards [GlobalTheory.RealPlaceCompare.ae_qf hfib (sg (e none))] with y hy
    have hyk : (fun i => (uMat (hf.equiv (σ y)) *ᵥ x₀) (f i)) = y := by
      rw [← act_symm hf (hf.equiv (σ y)) x₀, ContinuousMulEquiv.symm_apply_apply]
      exact hσ.2 y hy
    have hpt : ∀ g', φ (σ y * hf.equiv.symm (j (hf'.equiv g'))) =
        ENNReal.ofReal (gaussSp y) * b (j (hf'.equiv g'⁻¹) * (hf.equiv (σ y))⁻¹) := by
      intro g'
      have h1 : hf.equiv (σ y * hf.equiv.symm (j (hf'.equiv g'))) =
          hf.equiv (σ y) * j (hf'.equiv g') := by
        rw [map_mul, ContinuousMulEquiv.apply_symm_apply]
      have h2 : uMat (hf.equiv (σ y) * j (hf'.equiv g')) *ᵥ x₀ = uMat (hf.equiv (σ y)) *ᵥ x₀ := by
        have h5 : uMat (hf.equiv (σ y) * j (hf'.equiv g')) =
            uMat (hf.equiv (σ y)) * uMat (j (hf'.equiv g')) := rfl
        rw [h5, ← Matrix.mulVec_mulVec, (hj _).1]
      have h3 : (hf.equiv (σ y) * j (hf'.equiv g'))⁻¹ =
          j (hf'.equiv g'⁻¹) * (hf.equiv (σ y))⁻¹ := by
        simp [_root_.mul_inv_rev, map_inv]
      have h4 : gauss (uMat (hf.equiv (σ y)) *ᵥ x₀) = gaussSp y := by
        rw [← gaussSp_comp f (uMat (hf.equiv (σ y)) *ᵥ x₀), hyk]
      show ENNReal.ofReal (gauss (uMat (hf.equiv (σ y * hf.equiv.symm (j (hf'.equiv g')))) *ᵥ x₀)) *
        b (hf.equiv (σ y * hf.equiv.symm (j (hf'.equiv g'))))⁻¹ = _
      rw [h1, h2, h3, h4]
    rw [lintegral_congr hpt, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_map_symm hf' (ENNReal.ofReal c')]
    simp only [map_inv, ContinuousMulEquiv.apply_symm_apply, inv_inv]
    rw [hbint, mul_one]
  have hfun : (fun t : ℝ => ∫ y in {y : Sp P Q | qf y ≤ t}, gaussSp y) =
      fun t => ∫ y in {y : Fin (n + 1) → ℂ | qEps ε y ≤ t}, gauss y :=
    funext fun t => integral_sublevel hf t
  have hder := ((GlobalTheory.T.gaussianQuadricDensity_exists_pos_continuous (n + 1) ε).1 (sg (e none)) hβ).1
  rw [← hfun] at hder
  have hL := lintegral_map_symm hf (ENNReal.ofReal c) φ
  calc ENNReal.ofReal c * ∫⁻ g, ENNReal.ofReal (gauss ((uMat g)⁻¹ *ᵥ x₀)) * b g ∂(Formalism.REAL.muG ε)
      = ∫⁻ g, φ g ∂((ENNReal.ofReal c • Formalism.REAL.muG ε).map hf.equiv.symm) := by
        rw [hL]
        congr 1
        refine lintegral_congr fun k => ?_
        simp only [φ, ContinuousMulEquiv.apply_symm_apply, inv_inv, huinv]
    _ = ∫⁻ y, (∫⁻ g', φ (σ y * hf.equiv.symm (j (hf'.equiv g')))
          ∂((ENNReal.ofReal c' • Formalism.REAL.muG ε').map hf'.equiv.symm)) ∂(fib (sg (e none))) := hQ
    _ = ∫⁻ y, ENNReal.ofReal (gaussSp y) ∂(fib (sg (e none))) := lintegral_congr_ae hin
    _ = ENNReal.ofReal (2 ^ (n + 1) * gaussDens ε (GlobalTheory.GaussMean.sgn ℝ s)) := by
        rw [GlobalTheory.T.lintegral_gaussian_hermitianNormFibre_eq_deriv P Q fib (sg (e none)) _ hfib hβ hder, hes,
          GlobalTheory.Mem.Vol.Scale.Sorts.add_eq f]
end GlobalTheory.GaugeQuot
