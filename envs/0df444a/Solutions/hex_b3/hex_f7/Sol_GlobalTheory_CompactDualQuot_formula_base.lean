-- Prove2me | solution 1 for GlobalTheory.CompactDualQuot.formula_base
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:49:37.787699+00:00
-- url     : https://prove2.me/submissions/95d0b599-1883-4b00-a9c0-800e56a18c6d

import Mathlib
import Definitions.hex_a1.hex_b1.Def_Formalism_LocalRingCardinality_DataCD
import Definitions.hex_82.hex_b3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GenusMassVolumes
import Definitions.hex_59.hex_9e.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PerpendicularEmbedding
import Definitions.hex_29.hex_33.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousMatrixEntryAbsSum
import Definitions.hex_82.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MeasurePreservingGlue
import Definitions.hex_fb.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsBorelSectionUnitaryOrbitQuadric
import Definitions.hex_ae.hex_59.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqEqOfOmegaDensity
import Definitions.hex_aa.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_HaarUpqIsMulRightInvariant
import Definitions.hex_73.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UpqLocallyCompactGroup
import Definitions.hex_95.hex_06.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryExpLieBallComparableEntryGaugeStatement
import Definitions.hex_e7.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_TendstoSublevelDensityProdMeasureStatement
import Definitions.hex_95.hex_17.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianNormFibreMeasureEqPolarCoordinatesStatement
import Definitions.hex_84.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadricPointGaugePolarCoordinatesCompareTangentGStatement
import Definitions.hex_8d.hex_57.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_UnitaryLieVolumeBallSplitBasisVectorStatement
import Definitions.hex_7f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsTangentBorelSectionQuadricStatement
import Definitions.hex_06.hex_07.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_QuadricPointGaugeSectionMulBlockCompareStatement
import Definitions.hex_60.hex_46.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsUnitaryBlockEmbeddingOntoStabiliserStatement
import Definitions.hex_2d.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_HermitianNormFibreMeasureFiniteInvariantStatement
import Definitions.hex_24.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_InvariantMeasureQuadricMulHaarStabilizerStatement
import Definitions.hex_76.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsIsOrthogonalComplementIsometryEmbeddingTraStatement
import Definitions.hex_db.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_OrthogonalComplementUnitaryEmbeddingConjBlockStatement
import Definitions.hex_77.hex_84.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_PositiveDefiniteUnitSphereMassProofStatement
import Definitions.hex_82.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_IsCompactMatrixEntryAbsSumSublevel
import Theorems.hex_58.hex_8b.Thm_GlobalTheory_CompactDualQuot_const_mul_density
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f0.hex_77.Thm_GlobalTheory_CompactDualQuot_card_eq
import Theorems.hex_38.hex_64.Thm_GlobalTheory_CompactDualQuot_qf_baseVec
import Theorems.hex_1e.hex_b2.Thm_GlobalTheory_CompactDualQuot_sg_ne_zero
import Theorems.hex_85.hex_80.Thm_GlobalTheory_FibrePolar_glue_none
import Theorems.hex_27.hex_24.Thm_GlobalTheory_FibrePolar_glue_some
import Theorems.hex_66.hex_f0.Thm_GlobalTheory_QuadricSection_exists_isSection
import Theorems.hex_5a.hex_8e.Thm_GlobalTheory_RealPlaceCompare_ae_qf
import Theorems.hex_e0.hex_28.Thm_GlobalTheory_T_exists_unitaryBlockEmbedding_onto_stabiliser
import Theorems.hex_cb.hex_24.Thm_GlobalTheory_T_hermitianNormFibreMeasure_finite_invariant
import Theorems.hex_a5.hex_ad.Thm_GlobalTheory_T_invariant_measure_quadric_mul_haar_stabilizer
import Theorems.hex_e1.hex_ba.Thm_GlobalTheory_T_positiveDefiniteUnitSphereMass_proof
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
open GlobalTheory GlobalTheory.CompactDualQuot
open MeasureTheory Matrix Filter Topology Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.PerpendicularEmbedding
open scoped ENNReal NNReal Pointwise
variable {P Q P' Q' : ℕ}
namespace GlobalTheory.CompactDualQuot
theorem _root_.solution (c : CDHaar) (e : Option (Fin P' ⊕ Fin Q') ≃ (Fin P ⊕ Fin Q))
    (he : SignCompat e) {fib : ℝ → Measure (Sp P Q)} (hf : IsDxDq fib)
    (j : UpqT P' Q' →* UpqT P Q) (hj : IsBlockEmb e j) (hjc : IsClosedEmbedding j)
    (hjr : Set.range j = {g | act g (baseVec e) = baseVec e})
    {s : Sp P Q → UpqT P Q} (hs : IsSection (sg (e none)) (baseVec e) s)
    {f : UpqT P Q → ℝ≥0∞} (hfm : Measurable f) :
    ∫⁻ y, (∫⁻ g', f (s y * j g') ∂(c.cd P' Q')) ∂(fib (sg (e none))) =
      ENNReal.ofReal (cM (P + Q)) * ∫⁻ g, f g ∂(c.cd P Q) := by
  obtain ⟨a, ha0, hat, ha1, ha2⟩ := c.trick P Q
  obtain ⟨a', -, hat', ha1', ha2'⟩ := c.trick P' Q'
  haveI := c.haar P' Q'
  haveI := c.haar (P' + Q') 0
  haveI := c.prob (P' + Q')
  haveI := c.prob (P + Q)
  obtain ⟨κ, hκ⟩ := GlobalTheory.T.invariant_measure_quadric_mul_haar_stabilizer P Q P' Q' _ _ j _ _ _ hjc hjr (GlobalTheory.T.hermitianNormFibreMeasure_finite_invariant P Q fib _ hf (sg_ne_zero _)).1
    (GlobalTheory.RealPlaceCompare.ae_qf hf _) (GlobalTheory.T.hermitianNormFibreMeasure_finite_invariant P Q fib _ hf (sg_ne_zero (e none))).2
    (c.haar P Q) (c.haar P' Q')
  have k1 := const_mul_density e he hf j hj hjc.continuous
    (fun g => (hjr ▸ Set.mem_range_self g : j g ∈ {g | act g (baseVec e) = baseVec e}))
    hat hat' ha1 ha1' κ hκ
  have hcard := card_eq e
  let e₀ : Option (Fin (P' + Q') ⊕ Fin 0) ≃ (Fin (P + Q) ⊕ Fin 0) :=
    Fintype.equivOfCardEq (by simp [hcard])
  have sg0 : ∀ {n : ℕ} (i : Fin n ⊕ Fin 0), sg i = 1 := fun i => by
    rcases i with i | i
    · rfl
    · exact i.elim0
  have he₀ : SignCompat e₀ := fun i => by rw [sg0, sg0]
  obtain ⟨j₀, hj₀, hjc₀, hjr₀⟩ := GlobalTheory.T.exists_unitaryBlockEmbedding_onto_stabiliser _ _ _ _ e₀ he₀
  obtain ⟨⟨fib₀, hf₀⟩, hmass⟩ := GlobalTheory.T.positiveDefiniteUnitSphereMass_proof (P + Q) (by omega)
  obtain ⟨κ₀, hκ₀⟩ := GlobalTheory.T.invariant_measure_quadric_mul_haar_stabilizer _ _ _ _ _ _ j₀ _ _ _ hjc₀ hjr₀
    (GlobalTheory.T.hermitianNormFibreMeasure_finite_invariant _ _ fib₀ _ hf₀ (sg_ne_zero _)).1
    (GlobalTheory.RealPlaceCompare.ae_qf hf₀ _) (GlobalTheory.T.hermitianNormFibreMeasure_finite_invariant _ _ fib₀ _ hf₀ (sg_ne_zero (e₀ none))).2
    (c.haar (P + Q) 0) (c.haar (P' + Q') 0)
  have k2 := const_mul_density e₀ he₀ hf₀ j₀ hj₀ hjc₀.continuous
    (fun g => (hjr₀ ▸ Set.mem_range_self g : j₀ g ∈ {g | act g (baseVec e₀) = baseVec e₀}))
    hat hat' ha2 ha2' κ₀ hκ₀
  obtain ⟨s₀, hs₀⟩ := GlobalTheory.QuadricSection.exists_isSection _ _ _ _ (sg_ne_zero (e₀ none))
    (qf_baseVec e₀)
  have k3 := hκ₀ s₀ hs₀ (fun _ => 1) measurable_const
  simp only [lintegral_const, measure_univ, mul_one, one_mul, sg0, hmass fib₀ hf₀] at k3
  rw [hκ s hs f hfm, (ENNReal.mul_left_inj ha0 hat).1 (k1.trans k2.symm), k3]
end GlobalTheory.CompactDualQuot
