-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.pointwise_integration_by_parts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T08:20:34.95623+00:00
-- url     : https://prove2.me/submissions/f6e387eb-892e-4f7b-b099-8889b5f90953

import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_26.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BlockEstimateTheorem
import Definitions.hex_e1.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_HereditaryPositivity
import Definitions.hex_93.hex_38.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialLemmaE
import Definitions.hex_9f.hex_b9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_DiagonalEntryIdentity
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_6e.hex_32.Def_Formalism_FormalDegreeBessel_FinalWR
import Definitions.hex_18.hex_fd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BoxOne
import Definitions.hex_5b.hex_cf.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DualVolumePowerIdentity
import Definitions.hex_a7.hex_e2.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ChebyshevExtremalPolynomials
import Definitions.hex_f3.hex_65.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FacSuccOfNotMem
import Definitions.hex_cf.hex_75.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdditiveCharacterPsi
import Definitions.hex_6e.hex_a0.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AffineChangeOfVariables
import Definitions.hex_4a.hex_b9.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StabilizerBlockPoint
import Definitions.hex_d3.hex_97.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ContinuousInvUpper
import Definitions.hex_a5.hex_4d.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OrbitalIntegralConvergesAbs
import Definitions.hex_dc.hex_4b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_Markov
import Definitions.hex_50.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneLevelInequality
import Definitions.hex_4d.hex_e4.Def_Formalism_LatticeTheta_ThetaShiftInversion
import Mathlib
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Definitions.hex_79.hex_ca.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalDataRealPlace
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_c7.hex_4e.Def_Formalism_LatticeRigidity_RecursionUnrestrictedFalse
import Definitions.hex_bd.hex_7a.Def_Formalism_HermitianCurvature_StatementTA
import Definitions.hex_f5.hex_5c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OscillatoryIntegralBounds
import Theorems.hex_5b.hex_43.Thm_Formalism_MainNotions_InterlacingSignCuts_isBB
import Theorems.hex_b4.hex_af.Thm_Formalism_MainNotions_InterlacingSignCuts_diff_B
import Theorems.hex_d6.hex_4b.Thm_Formalism_MainNotions_InterlacingSignCuts_wirtBar_B
import Theorems.hex_c6.hex_5f.Thm_Formalism_MainNotions_InterlacingSignCuts_wirt_B
import Theorems.hex_06.hex_73.Thm_Formalism_MainNotions_InterlacingSignCuts_wirtBar_inv_mul
import Theorems.hex_55.hex_74.Thm_Formalism_MainNotions_InterlacingSignCuts_wirt_conjInv_mul
import Theorems.hex_19.hex_64.Thm_P2M_Formalism_MainNotions_InterlacingSignCuts_wirtBar_neg__64b9b15b64d3
import Theorems.hex_02.hex_30.Thm_P2M_Formalism_MainNotions_InterlacingSignCuts_wirt_neg__b42ed7b408ae
import Theorems.hex_6d.hex_b0.Thm_Formalism_MainNotions_InterlacingSignCuts_normSq_c
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_9d.hex_a8.Thm_Formalism_QuantumDeterminants_WRPres_differentiableAt_of_mem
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
open Formalism.QuantumDeterminants Matrix
open scoped ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts
variable {m : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
namespace Formalism.MainNotions.InterlacingSignCuts
theorem _root_.solution : Formalism.MainNotions.S.UnitaryLevelOperators.stIBP := by
  intro m E _ _ B l Y x z hx hz c hc
  have hx0 := WRPres.differentiableAt_of_mem (hx 0) hc
  have hz0 := WRPres.differentiableAt_of_mem (hz 0) hc
  have hcl : c l ≠ 0 := hc l
  have hcs : star (c l) ≠ 0 := by simpa using hcl
  have hβ := diff_B B hx0 hz0
  have e1 : (fun c' => B (x 0 c') (opMatApply (TmatStar l (Y : ℂ)) z 1 c') / (Complex.normSq (c' l) : ℂ)) =
      fun c' => -((c' l)⁻¹ • B (x 0 c') (z 0 c')) := by
    funext c'
    by_cases h0 : c' l = 0
    · simp [h0]
    · have h0s : (starRingEnd ℂ) (c' l) ≠ 0 := by simpa using h0
      simp only [opMatApply, TmatStar, Fin.sum_univ_two, normSq_c]
      simp [cbOp]
      field_simp
  have e2 : (fun c' => B (x 0 c') (opMatApply (Formalism.MainNotions.S.UnitaryLevelOperators.TmatVStar l (Y : ℂ)) z 1 c') /
      (Complex.normSq (c' l) : ℂ)) = fun c' => -((star (c' l))⁻¹ • B (x 0 c') (z 0 c')) := by
    funext c'
    by_cases h0 : c' l = 0
    · simp [h0]
    · have h0s : (starRingEnd ℂ) (c' l) ≠ 0 := by simpa using h0
      simp only [opMatApply, Formalism.MainNotions.S.UnitaryLevelOperators.TmatVStar, Fin.sum_univ_two, normSq_c]
      simp [cOp]
      field_simp
  have hcs' : (starRingEnd ℂ) (c l) ≠ 0 := by simpa using hcl
  have hY : ∀ u v : E, B (Y • u) v = (Y : ℂ) * B u v := fun u v => by
    have h := (isBB B).smul_left Y u v
    simpa using h
  constructor
  · rw [e1, wirtBar_neg', wirtBar_inv_mul hβ l hcl, wirtBar_B B hx0 hz0, normSq_c]
    simp only [opMatApply, Tmat, TmatStar, Fin.sum_univ_two]
    simp [pOp, pbOp, hc, cOp, ciOp, cbOp, cbiOp, hY]
    field_simp
    ring
  · rw [e2, wirt_neg', wirt_conjInv_mul hβ l hcl, wirt_B B hx0 hz0, normSq_c]
    simp only [opMatApply, TmatV, Formalism.MainNotions.S.UnitaryLevelOperators.TmatVStar, Fin.sum_univ_two]
    simp [pOp, pbOp, hc, cOp, ciOp, cbOp, cbiOp, hY]
    field_simp
    ring
end Formalism.MainNotions.InterlacingSignCuts
