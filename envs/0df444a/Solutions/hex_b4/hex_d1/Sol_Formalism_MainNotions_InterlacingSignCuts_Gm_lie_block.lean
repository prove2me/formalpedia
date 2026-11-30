-- Prove2me | solution 1 for Formalism.MainNotions.InterlacingSignCuts.Gm.lie_block
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:37:56.357431+00:00
-- url     : https://prove2.me/submissions/beafd136-8f42-48ba-92d2-09af342455d8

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
import Theorems.hex_84.hex_43.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_SUk_strictUpper
import Theorems.hex_bd.hex_99.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_upperUni_exp
import Theorems.hex_94.hex_01.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_blk_smul
import Theorems.hex_83.hex_d4.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_exp_blk
import Theorems.hex_63.hex_00.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_entry_zero_of_const
import Theorems.hex_bc.hex_6a.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_strictUpper_smul
import Theorems.hex_f4.hex_2e.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_strictUpper_coordU
import Theorems.hex_94.hex_ea.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_emb_eB
import Theorems.hex_d7.hex_7b.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_stabU_block
import Theorems.hex_a9.hex_77.Thm_Formalism_MainNotions_InterlacingSignCuts_Gm_stabU_block_form
import Theorems.hex_f8.hex_d1.Thm_Formalism_FourierDecayAlt_P_G2_blk_cc
import Theorems.hex_9c.hex_42.Thm_Formalism_FourierDecayAlt_P_G2_blk_cl
import Theorems.hex_c8.hex_3d.Thm_Formalism_FourierDecayAlt_P_G2_blk_lc
import Theorems.hex_ff.hex_1a.Thm_Formalism_FourierDecayAlt_P_G2_blk_ll
import Theorems.hex_54.hex_b4.Thm_Formalism_FourierDecayAlt_P_G4_blk_cc
import Theorems.hex_17.hex_c5.Thm_Formalism_FourierDecayAlt_P_G4_blk_cl
import Theorems.hex_91.hex_21.Thm_Formalism_FourierDecayAlt_P_G4_blk_lc
import Theorems.hex_87.hex_13.Thm_Formalism_FourierDecayAlt_P_G4_blk_ll
import Theorems.hex_ed.hex_6d.Thm_Formalism_FourierDecayAlt_P_G5_blk_cc
import Theorems.hex_2d.hex_e8.Thm_Formalism_FourierDecayAlt_P_G5_blk_cl
import Theorems.hex_d3.hex_c6.Thm_Formalism_FourierDecayAlt_P_G5_blk_lc
import Theorems.hex_11.hex_d8.Thm_Formalism_FourierDecayAlt_P_G5_blk_ll
import Theorems.hex_d0.hex_a2.Thm_Formalism_FourierDecayAlt_P_G7_strictUpper_smul
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.InterlacingSignCuts Formalism.MainNotions.InterlacingSignCuts.Gm
open Formalism.MainNotions.S Formalism.MainNotions.S.UnitaryLevelOperators Formalism.FourierDecayAlt.G Formalism.FourierDecayAlt.P
namespace Formalism.MainNotions.InterlacingSignCuts.Gm
theorem _root_.solution (n : ℕ) (t c : ℂ) (ht : t ≠ 0) (hc : c ≠ 0) :
    lieOf (stabU (gTC (n + 1) t c)) = Set.range (emb (eB n)) := by
  ext X
  constructor
  · intro hX
    have hform : ∀ τ : ℝ, ∃ k : Matrix (Fin n) (Fin n) ℂ, IsUpperUni k ∧ NormedSpace.exp ((τ : ℂ) • X) = blk k 0 0 1 :=
      fun τ => stabU_block_form n t c ht hc _ (hX τ)

    have hcl : ∀ i : Fin n, X i.castSucc (Fin.last n) = 0 := fun i =>
      entry_zero_of_const X _ _ 0 fun τ => by
        obtain ⟨k, _, hk⟩ := hform τ
        rw [hk, G5.blk_cl]; rfl
    have hlc : ∀ j : Fin n, X (Fin.last n) j.castSucc = 0 := fun j =>
      entry_zero_of_const X _ _ 0 fun τ => by
        obtain ⟨k, _, hk⟩ := hform τ
        rw [hk, G5.blk_lc]; rfl
    have hll : X (Fin.last n) (Fin.last n) = 0 :=
      entry_zero_of_const X _ _ 1 fun τ => by
        obtain ⟨k, _, hk⟩ := hform τ
        rw [hk, G5.blk_ll]
    have hcc : IsStrictUpper (Matrix.of fun i j : Fin n => X i.castSucc j.castSucc) := by
      intro i j hij
      rcases hij.lt_or_eq with h | h
      · exact entry_zero_of_const X _ _ 0 fun τ => by
          obtain ⟨k, hk1, hk⟩ := hform τ
          rw [hk, G5.blk_cc]; exact hk1.2 i j h
      · subst h
        exact entry_zero_of_const X _ _ 1 fun τ => by
          obtain ⟨k, hk1, hk⟩ := hform τ
          rw [hk, G5.blk_cc]; exact hk1.1 _
    refine ⟨coordU (Matrix.of fun i j : Fin n => X i.castSucc j.castSucc), ?_⟩
    rw [emb_eB, strictUpper_coordU hcc]
    ext i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp [G5.blk_cc, G5.blk_cl, G5.blk_lc, G5.blk_ll, hcl, hlc, hll]
  · rintro ⟨v, rfl⟩ τ
    rw [emb_eB, blk_smul, strictUpper_smul]
    simp only [smul_zero, mul_zero]
    rw [exp_blk (SUk_strictUpper _), Matrix.mulVec_zero]
    exact stabU_block n t c ht hc _ (upperUni_exp (SUk_strictUpper _))
end Formalism.MainNotions.InterlacingSignCuts.Gm
