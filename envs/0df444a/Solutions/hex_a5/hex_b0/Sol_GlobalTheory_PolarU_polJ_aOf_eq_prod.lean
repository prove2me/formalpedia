-- Prove2me | solution 1 for GlobalTheory.PolarU.polJ_aOf_eq_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T05:23:24.158332+00:00
-- url     : https://prove2.me/submissions/578e1f48-194c-42ee-a175-72e9372ba9bf

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_cb.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousExptPY
import Definitions.hex_64.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverUpqClosureExpTopAndCartanStatement
import Definitions.hex_1f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPQCoverUnimodularStatement
import Definitions.hex_02.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolarJacobianBlockDiagConjInvariantStatement
import Definitions.hex_96.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSvdStatement
import Definitions.hex_ac.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryCoverLiftBlockDiagonalStatement
import Definitions.hex_34.hex_15.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SinhcAdMulVecOfAdSqEigenStatement
import Definitions.hex_21.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AdMatSqMulVecAdSqEigenvectorMatrixUnitPStatement
import Definitions.hex_05.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetAdSqEigenvectorMatrixUnitPNeZeroStatement
import Definitions.hex_b9.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdSinhcRootValueOfMatrixUnitPStatement
import Definitions.hex_26.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasDerivAtExpTwoAddSmulSinhcAdjointStatement
import Definitions.hex_4c.hex_64.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HasStrictFDerivAtExpTwoUpperRightBlockElementPStatement
import Definitions.hex_99.hex_63.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SinhcAdjointApplyMatrixUpperRightBlockElementPStatement
import Definitions.hex_fe.hex_32.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DetSinhcAdjointUpperRightCoordEqPolJStatement
import Definitions.hex_6e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsContinuousOnPolarLogStatement
import Definitions.hex_8d.hex_70.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsHomeomorphicActionOfCoverOnPStatement
import Definitions.hex_ed.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JacobianActionUpperRightBlockExpCoordsStatement
import Definitions.hex_8c.hex_96.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MapWithDensityOfJacobianComplexMatricesStatement
import Definitions.hex_af.hex_98.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ContinuousPolarCoordinatesJacobianStatement
import Definitions.hex_ce.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsCompactDetSqrtCoverMaxCompactStatement
import Definitions.hex_ba.hex_86.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsBiinvariantProbabilityOnCompactSubgroupStatement
import Definitions.hex_56.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LintegralHaarEqCompactSubgroupTransversalStatement
import Definitions.hex_27.hex_99.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PolarCoordinatesUnitaryPQDoubleCover
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_b5.hex_ae.Thm_GlobalTheory_PolarU_eigenvectorMatrix_eq_zero_of_sameBlock
import Theorems.hex_23.hex_ac.Thm_GlobalTheory_T_adMat_sq_mulVec_adSqEigenvectorMatrixUnitP
import Theorems.hex_da.hex_ec.Thm_GlobalTheory_T_det_adSqEigenvectorMatrix_ne_zero
import Theorems.hex_40.hex_8f.Thm_GlobalTheory_T_sinhcAd_mulVec_of_adSq_eigen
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
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible GlobalTheory.PolarU Matrix MeasureTheory
noncomputable section
open GlobalTheory GlobalTheory.PolarU
namespace GlobalTheory.PolarU
theorem _root_.solution (p q : ℕ) (h : ℕ → ℝ) :
    polJ (aOf p q h) = ∏ ab : PIx p q, shc (rootP h ab.1) := by
  set S := (sinhcAd (aOf p q h)).submatrix (Subtype.val : PIx p q → Ix p q × Ix p q) Subtype.val with hS
  set P : Matrix (PIx p q) (PIx p q) ℂ := Matrix.of fun (cd ab : PIx p q) => eigP ab.1 cd.1 with hP
  have key : S * P = P * Matrix.diagonal fun ab : PIx p q => ((shc (rootP h ab.1) : ℝ) : ℂ) := by
    ext cd ab
    have h1 := congrFun (GlobalTheory.T.sinhcAd_mulVec_of_adSq_eigen p q _ _ _ (GlobalTheory.T.adMat_sq_mulVec_adSqEigenvectorMatrixUnitP p q h ab)) cd.1
    rw [Matrix.mul_diagonal, Matrix.mul_apply]
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at h1
    rw [← Fintype.sum_subtype_add_sum_subtype (fun x : Ix p q × Ix p q => ¬ sameBlock x.1 x.2)] at h1
    rw [Finset.sum_eq_zero (s := Finset.univ) (f := fun i : {x : Ix p q × Ix p q // ¬ ¬ sameBlock x.1 x.2} =>
      sinhcAd (aOf p q h) cd.1 i.1 * eigP ab.1 i.1)
      (fun i _ => by rw [eigenvectorMatrix_eq_zero_of_sameBlock ab i.1 (not_not.1 i.2), mul_zero]), add_zero] at h1
    simp only [hS, hP, Matrix.submatrix_apply, Matrix.of_apply]
    rw [mul_comm (eigP _ _)]
    exact h1
  have h2 := congrArg Matrix.det key
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, mul_comm] at h2
  have h3 := mul_left_cancel₀ (GlobalTheory.T.det_adSqEigenvectorMatrix_ne_zero p q) h2
  unfold polJ
  rw [← hS, h3, ← Complex.ofReal_prod, Complex.ofReal_re]
end GlobalTheory.PolarU
