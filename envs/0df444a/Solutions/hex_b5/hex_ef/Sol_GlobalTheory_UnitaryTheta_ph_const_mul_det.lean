-- Prove2me | solution 1 for GlobalTheory.UnitaryTheta.ph_const_mul_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T07:42:15.892367+00:00
-- url     : https://prove2.me/submissions/36c619fd-e3c3-4523-9b16-caf6cec39e0a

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
import Theorems.hex_0c.hex_ad.Thm_GlobalTheory_UnitaryTheta_ph_of_mul_pos
import Theorems.hex_ec.hex_14.Thm_Formalism_DivisionValues_LocalCovolumeBasis_key
import Theorems.hex_22.hex_e9.Thm_Formalism_FrobeniusOrbits_Final_real
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_08.hex_44.Thm_GlobalTheory_UnitaryTheta_Graph_ph_det_mul_integral
import Theorems.hex_e0.hex_3a.Thm_GlobalTheory_UnitaryTheta_KerSum_kerSum_spec
import Theorems.hex_dd.hex_d7.Thm_GlobalTheory_UnitaryTheta_formV_apply
import Theorems.hex_72.hex_2e.Thm_GlobalTheory_UnitaryTheta_integral_heis_kerSum_diag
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
open Complex MeasureTheory GlobalTheory.Phase
open scoped BigOperators ComplexConjugate Real Classical
namespace GlobalTheory.UnitaryTheta
theorem _root_.solution {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V] [FiniteDimensional ℂ V]
    [MeasurableSpace V] [BorelSpace V] (μ : Measure V) [μ.IsAddHaarMeasure] (H : Sesq V) (hH : IsPosHerm H)
    (a : V ≃ₗ[ℂ] V) (ha : ∀ z w, H (a z) (a w) = H z w) (hdet : LinearMap.det (1 - (a : V →ₗ[ℂ] V)) ≠ 0)
    (Λ Λ' : AddSubgroup V) [DiscreteTopology Λ] (hfg : Λ.FG) (hle : Λ' ≤ Λ)
    (hfi : (Λ'.addSubgroupOf Λ).FiniteIndex) (haΛ : ∀ y ∈ Λ', a y ∈ Λ) (α : V → ℂ) (hα : IsSemichar H Λ α)
    (hαa : ∀ y ∈ Λ', α (a y) = α y) (Fd : Set V) (hFd : IsAddFundamentalDomain Λ' Fd μ) (h0 : μ Fd ≠ 0)
    (hfin : μ Fd ≠ ⊤) (θ : V → ℂ)
    (hline : ∀ F : V → ℂ, Differentiable ℂ F → (∀ x ∈ Λ, ∀ z, α x * Heisenberg₂ H x F z = F z) → ∃ b : ℂ, F = b • θ)
    {Q : Type} [Fintype Q] (r : Q → V) (hr : ∀ q, ∀ y ∈ Λ', ∃ m : ℤ, (H (r q) y).im = m)
    (q₀ : Q) (hq : ∀ q, r q ∈ Λ ↔ q = q₀) (c : ℂ)
    (hc : ∀ z, θ (a z) = c * ∑ q, α (r q) * Heisenberg₂ H (r q) θ z) :
    Ph (c * LinearMap.det (1 - (a : V →ₗ[ℂ] V))) := by
  have hL := Graph.ph_det_mul_integral V μ H hH a ha hdet Λ Λ' hfg hle hfi haΛ α hα hαa Fd hFd
  obtain ⟨-, hd, hf⟩ := KerSum.kerSum_spec V H hH Λ α hα
  have hR := fun q => integral_heis_kerSum_diag V μ H hH Λ Λ' hle α hα Fd hFd hfin (r q) (hr q)
  have key : ∀ z, kerSum H Λ α z (a z) * cexp (-(π : ℂ) * H z z) =
      c * ∑ q, α (r q) * (Heisenberg₂ H (r q) (kerSum H Λ α z) z * cexp (-(π : ℂ) * H z z)) := by
    intro z
    obtain ⟨b, hb⟩ := hline _ (hd z) (hf z)
    rw [hb, Pi.smul_apply, hc z, smul_eq_mul, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun q _ => ?_
    simp only [Heisenberg₂, Pi.smul_apply, smul_eq_mul]
    ring
  have hr0 : r q₀ ∈ Λ := (hq q₀).2 rfl
  have hα0 : α (r q₀) * α (-r q₀) = 1 := by
    have e := hα.2.2 _ hr0 _ (Λ.neg_mem hr0)
    have e0 := hα.2.2 0 Λ.zero_mem 0 Λ.zero_mem
    have him : (H (r q₀) (r q₀)).im = 0 := by
      have := congrArg Complex.im (hH.1 (r q₀) (r q₀))
      simp only [conj_im] at this
      linarith
    simp only [add_neg_cancel, map_neg, neg_im, him, neg_zero, ofReal_zero, mul_zero, Complex.exp_zero,
      mul_one] at e
    simp only [add_zero, map_zero, zero_im, ofReal_zero, mul_zero, Complex.exp_zero, mul_one] at e0
    rcases hα.1 0 Λ.zero_mem with h | h
    · rw [← e, h]
    · rw [h] at e0; norm_num at e0
  simp only [key] at hL
  rw [integral_const_mul, integral_finsetSum _ (fun q _ => (hR q).1.const_mul _)] at hL
  simp only [integral_const_mul, fun q => (hR q).2, hq, mul_ite, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, if_true] at hL
  refine ph_of_mul_pos (t := μ.real Fd) (ENNReal.toReal_pos h0 hfin) ?_
  convert hL using 1
  linear_combination (-(LinearMap.det (1 - (a : V →ₗ[ℂ] V)) * c * (μ.real Fd : ℂ))) * hα0
end GlobalTheory.UnitaryTheta
