-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.Gm.OmG_long
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:46:09.300154+00:00
-- url     : https://prove2.me/submissions/7414f63d-6ba1-47a3-8c0e-cfba5582dde6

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
import Theorems.hex_bd.hex_04.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_WeilData_vector
import Theorems.hex_aa.hex_8b.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_of_toM
import Theorems.hex_04.hex_cc.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_psiLow_eq
import Theorems.hex_70.hex_a8.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_psiUp_eq
import Theorems.hex_2a.hex_a7.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_psi_zero
import Theorems.hex_3c.hex_11.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_hfun_inv
import Theorems.hex_78.hex_87.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_hfun_aesm
import Theorems.hex_fd.hex_a7.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_M_conc
import Theorems.hex_81.hex_70.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_gZW_eq
import Theorems.hex_3c.hex_8a.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_ptLong_inv_mul
import Theorems.hex_e6.hex_25.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_conjL
import Theorems.hex_d9.hex_81.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_secL_mem
import Theorems.hex_9b.hex_7c.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_PsiL_eq
import Theorems.hex_d6.hex_7f.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_weilLong
import Theorems.hex_62.hex_c5.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_ptLong_det_ne
import Theorems.hex_18.hex_4e.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_subSum_one
import Theorems.hex_99.hex_e1.Thm_Formalism_FourierDecayAlt_P_G4_lowerUni_conj
import Theorems.hex_6f.hex_ba.Thm_Formalism_FourierDecayAlt_P_G4_subSum_conj
import Theorems.hex_9a.hex_66.Thm_Formalism_FourierDecayAlt_P_G4_superSum_inv
import Theorems.hex_89.hex_06.Thm_Formalism_FourierDecayAlt_P_G4_upperUni_inv
import Theorems.hex_99.hex_82.Thm_Formalism_FourierDecayAlt_P_G4_upperUni_upper
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
open MeasureTheory Matrix
open scoped ContDiff
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts Formalism.MainNotions.InterlacingSignCuts.Gm
open Formalism.MainNotions.S.UnitaryLevelOperators Formalism.FourierDecayAlt.G Formalism.FourierDecayAlt.P
namespace Formalism.MainNotions.InterlacingSignCuts.Gm
theorem _root_.solution (hS : StabMeasLong) (n : ℕ) (β z : ℂ) (hβ : β ≠ 0) (hz : z ≠ 0)
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (Φ : Msq (n + 1) → E)
    (hΦ : ContinuousOn Φ {Z | mdet Z ≠ 0})
    (hi : Integrable (fun v : UT (n + 1) → ℂ => psi β (superSum (upper v)) • Φ (ptLong (n + 1) z * upper v))
      (muPi β (UT (n + 1))))
    (ν : Measure (Msq (n + 1) × Msq (n + 1))) (hν : IsOrbMeas β (gZW (n + 1) z) ν) (hconc : ν (LUs (n + 1))ᶜ = 0) :
    OmG β ν Φ (gZW (n + 1) z) = OmLong β n Φ z := by
  rw [gZW_eq] at hν ⊢
  obtain ⟨γ, W⟩ := weilLong hS (n + 1) β z hβ hz ν hν hconc
  have hinv : ∀ p ∈ LUs (n + 1), ∀ k, hfun β (toM (ptLong (n + 1) z)) Φ (actG (toM (ptLong (n + 1) z)) p (iU k)) =
      hfun β (toM (ptLong (n + 1) z)) Φ p := by
    intro p hp k
    refine hfun_inv β _ (ptLong_inv_mul (n + 1) z hz) Φ p hp _ (G4.upperUni_upper k) ?_ ?_
    · rw [conjL (n + 1) z hz]
      exact G4.lowerUni_conj (G4.upperUni_inv (G4.upperUni_upper k))
    · rw [conjL (n + 1) z hz, G4.subSum_conj]
      exact G4.superSum_inv (G4.upperUni_upper k)
  have hd := ptLong_det_ne (n + 1) z hz
  have := W.vector (hfun β (toM (ptLong (n + 1) z)) Φ)
    (fun v : UT (n + 1) → ℂ => psi β (superSum (upper v)) • Φ (ptLong (n + 1) z * upper v)) hinv ?_
    (hfun_aesm β _ hd Φ hΦ _ (M_conc (n + 1) β)) (hfun_aesm β _ hd Φ hΦ _ hconc) hi
  · exact this
  · intro k q
    rw [PsiL_eq (n + 1) z hz, hinv _ (secL_mem q)]
    unfold hfun secL
    simp only []
    rw [psiLow_eq, psiUp_eq, of_toM, of_toM, subSum_one, psi_zero, one_mul]
    show _ • Φ (toM (1 * ptLong (n + 1) z * upper q)) = _
    rw [Matrix.one_mul]
    rfl
end Formalism.MainNotions.InterlacingSignCuts.Gm
