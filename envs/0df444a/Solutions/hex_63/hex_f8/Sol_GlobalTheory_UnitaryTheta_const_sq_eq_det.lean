-- Prove2me | solution 1 for GlobalTheory.UnitaryTheta.const_sq_eq_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T08:11:46.110143+00:00
-- url     : https://prove2.me/submissions/ae1fdb3f-b2b5-42d9-8852-278f8957cc04

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_7d.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsAddHaarMeasurePi
import Definitions.hex_8c.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IntMIffInt
import Definitions.hex_d6.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InducedTypeThetaGenusOnePermutes
import Definitions.hex_93.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaTranslationIntertwinerUnitary
import Definitions.hex_06.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AdmissibleCharactersExist
import Definitions.hex_df.hex_30.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpaceSelfDualPairAtMostLine
import Definitions.hex_4e.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OddThetaFunctionExistenceUniqueness
import Definitions.hex_e5.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegerMapEqHalfOneAddSqrt
import Definitions.hex_49.hex_47.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CoordsAlongOrthonormalRealSubfieldBasis
import Definitions.hex_3f.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OrthoProductThetaMemThetaSpaceOfLattice
import Definitions.hex_37.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MeanSquareOrthoProductThetaEqProd
import Definitions.hex_94.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeisenbergReproducingKernelSumSpec
import Definitions.hex_f1.hex_21.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PhDetMulIntegral
import Definitions.hex_5c.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IntegralHeisKerSumDiag
import Definitions.hex_5d.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPullbackConstantSqEqDet
import Theorems.hex_69.hex_b9.Thm_GlobalTheory_UnitaryTheta_infinite_norm_one
import Theorems.hex_a9.hex_8d.Thm_GlobalTheory_UnitaryTheta_pullB_mem
import Theorems.hex_a9.hex_71.Thm_GlobalTheory_UnitaryTheta_iop_smul
import Theorems.hex_9a.hex_7a.Thm_GlobalTheory_UnitaryTheta_const_sq_of_det_ne_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_82.hex_ac.Thm_GlobalTheory_TripleIntertwiner_triple_constant
import Theorems.hex_dd.hex_d7.Thm_GlobalTheory_UnitaryTheta_formV_apply
import Theorems.hex_c7.hex_96.Thm_GlobalTheory_UnitaryTheta_map_hYY_smul_left
import Theorems.hex_90.hex_6f.Thm_GlobalTheory_UnitaryTheta_map_hYY_smul_right
import Theorems.hex_df.hex_1c.Thm_GlobalTheory_UnitaryTheta_onB_smul
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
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
attribute [local simp] GlobalTheory.UnitaryTheta.formV_apply
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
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
open GlobalTheory GlobalTheory.UnitaryTheta
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum MeasureTheory GlobalTheory.Phase
open scoped BigOperators
namespace GlobalTheory.UnitaryTheta
theorem _root_.solution : ∀ D : D7, LemmaCGaussConstant D := by
  intro D cc δ hC t0 ht N N' r b b' hb hb'
  let φ : D.host.K →+* ℂ := D.host.φ₀.comp (algebraMap D.host.K D.host.E)
  have hφ : ∀ z : D.host.K, D.host.φ₀ (z : D.host.E) = φ z := fun _ => rfl
  let G : Matrix (Fin r) (Fin r) ℂ := Matrix.of fun i j => φ (hYY D (b' j) (b i))
  have hGd : φ (Matrix.of fun i j => hYY D (b' j) (b i)).det = G.det := by
    rw [RingHom.map_det]; rfl
  obtain ⟨z, hz, hzn⟩ : ∃ z : D.host.K, φ z * (starRingEnd ℂ) (φ z) = 1 ∧
      φ z ∉ insert (1 : ℂ) (spectrum ℂ G) := by
    have hf : ((φ : D.host.K → ℂ) ⁻¹' (insert (1 : ℂ) (spectrum ℂ G))).Finite :=
      ((Matrix.finite_spectrum G).insert 1).preimage φ.injective.injOn
    obtain ⟨z, hz, hzn⟩ := (infinite_norm_one D).exists_notMem_finite hf
    exact ⟨z, hz, hzn⟩
  rw [Set.mem_insert_iff, not_or] at hzn
  have hb'' := onB_smul D b hb z hz
  obtain ⟨c₁, ζ₁, hζ₁, hs₁, he₁⟩ := const_sq_of_det_ne_zero D cc δ hC t0 ht N N' r b _ hb hb''
    (φ z • (1 : Matrix (Fin r) (Fin r) ℂ)) (fun i j => by
      rw [map_hYY_smul_left, hb.1 j i, hφ, hφ, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
      by_cases h : i = j
      · simp [h]
      · simp [h, Ne.symm h]) (by
      have : (1 - (φ z • (1 : Matrix (Fin r) (Fin r) ℂ)).conjTranspose) = (1 - star (φ z)) • 1 := by
        rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_one, sub_smul, one_smul]
      rw [this, Matrix.det_smul, Matrix.det_one, mul_one]
      refine pow_ne_zero _ (sub_ne_zero.2 fun h => hzn.1 ?_)
      rw [← star_star (φ z), ← h, star_one])
  obtain ⟨c₂, ζ₂, hζ₂, hs₂, he₂⟩ := const_sq_of_det_ne_zero D cc δ hC t0 ht N N' r _ b' hb'' hb'
    ((starRingEnd ℂ) (φ z) • G) (fun i j => by rw [map_hYY_smul_right]; rfl) (by
      have h1 : (1 - ((starRingEnd ℂ) (φ z) • G).conjTranspose) =
          (((starRingEnd ℂ) (φ z)) • (algebraMap ℂ (Matrix (Fin r) (Fin r) ℂ) (φ z) - G)).conjTranspose := by
        rw [smul_sub, Algebra.algebraMap_eq_smul_one, smul_smul, mul_comm, hz, one_smul, Matrix.conjTranspose_sub,
          Matrix.conjTranspose_one]
      rw [h1, Matrix.det_conjTranspose, star_ne_zero, Matrix.det_smul]
      refine mul_ne_zero (pow_ne_zero _ fun h => ?_) ?_
      · rw [h, mul_zero] at hz; exact zero_ne_one hz
      · exact ((Matrix.isUnit_iff_isUnit_det _).1 (spectrum.notMem_iff.1 hzn.2)).ne_zero)
  obtain ⟨μ, hμ, he⟩ := GlobalTheory.TripleIntertwiner.triple_constant D cc δ hC N N' _ _ _ (Or.inl ⟨r, b, hb, rfl⟩) (Or.inl ⟨r, _, hb'', rfl⟩)
    (Or.inl ⟨r, b', hb', rfl⟩) _ (pullB_mem D cc δ hC t0 ht N N' r b hb).1
  obtain ⟨m₁, hm₁, h₁⟩ := hζ₁
  obtain ⟨m₂, hm₂, h₂⟩ := hζ₂
  refine ⟨c₂ * c₁ * μ, ζ₁ * ζ₂ * μ ^ 2, 4 * (m₁ * m₂), by positivity, ?_, ?_, ?_⟩
  · rw [mul_pow, mul_pow, ← pow_mul μ, show 2 * (4 * (m₁ * m₂)) = 8 * (m₁ * m₂) by ring, pow_mul μ, hμ,
      show 4 * (m₁ * m₂) = m₁ * (4 * m₂) by ring, pow_mul ζ₁, h₁,
      show m₁ * (4 * m₂) = m₂ * (4 * m₁) by ring, pow_mul ζ₂, h₂]
    simp
  · rw [hφ, hGd, mul_pow, mul_pow, hs₁, hs₂, Matrix.det_smul, Matrix.det_smul, Matrix.det_one]
    have : φ z ^ Fintype.card (Fin r) * (starRingEnd ℂ) (φ z) ^ Fintype.card (Fin r) = 1 := by
      rw [← mul_pow, hz, one_pow]
    linear_combination ζ₁ * ζ₂ * μ ^ 2 * G.det * this
  · rw [he₂, he₁]
    funext w
    rw [iop_smul, he]
    ring
end GlobalTheory.UnitaryTheta
