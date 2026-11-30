-- Prove2me | solution 1 for Formalism.MainNotions.CayleySignature.second_hypothesis_of_lifting
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:40:07.647332+00:00
-- url     : https://prove2.me/submissions/5fccf740-4e96-412c-8538-d77834373502

import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Theorems.hex_1c.hex_80.Thm_Formalism_MainNotions_gap_at_least_of_low_gap
import Theorems.hex_90.hex_ec.Thm_Formalism_MainNotions_negative_count_of_sign_pattern
import Theorems.hex_6a.hex_ed.Thm_Formalism_MainNotions_positive_count_of_sign_pattern
import Theorems.hex_ea.hex_af.Thm_Formalism_MainNotions_cubic_numeric_inequality
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions Formalism.MainNotions.S NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace Formalism.MainNotions
namespace CayleySignature
theorem _root_.solution (D : D7) (h30 : PlaceDegreeData.DiscreteSeriesDecayBound D) : CayleySignature.adm2 D := by
  intro k r z c u v b hS H _ _ _ σ P hP hDS E hE X hX h hh
  obtain ⟨hk, _, _, _, _, _, hlam, _, _, t, htodd, ht5, _, hbig⟩ := hS
  set h1 : ℝ := 2 * ((CayleySignature.rk48 k r + (2 * r + 2) * t : ℕ) : ℝ) ^ 3 + (t : ℝ) + 3 with hh1
  have hmax : CayleySignature.LowGapGe (max h h1) r b := fun j hj => max_le (hh j hj) (hbig j hj).le
  have hgap := gap_at_least_of_low_gap k r v b (max h h1) hk hlam.1 hmax
  have hq := negative_count_of_sign_pattern k r hk
  have hnum : 120 * ((2 * r + k + 1 : ℕ) : ℝ) *
      ((min (PlaceDegreeData.pOf (CayleySignature.eps48 k r)) (PlaceDegreeData.qOf (CayleySignature.eps48 k r)) : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤ max h h1 := by
    refine le_trans ?_ (le_max_right _ _)
    have hmin : ((min (PlaceDegreeData.pOf (CayleySignature.eps48 k r)) (PlaceDegreeData.qOf (CayleySignature.eps48 k r)) : ℕ) : ℝ) ≤ (r : ℝ) + 1 := by
      have : min (PlaceDegreeData.pOf (CayleySignature.eps48 k r)) (PlaceDegreeData.qOf (CayleySignature.eps48 k r)) ≤ r + 1 := by rw [hq]; exact min_le_right _ _
      exact_mod_cast this
    have hr1 : (1 : ℝ) ≤ (r : ℝ) + 1 := by linarith [(Nat.cast_nonneg r : (0 : ℝ) ≤ r)]
    have e1 : ((min (PlaceDegreeData.pOf (CayleySignature.eps48 k r)) (PlaceDegreeData.qOf (CayleySignature.eps48 k r)) : ℕ) : ℝ) ^ ((3 : ℝ) / 2) ≤
        ((r : ℝ) + 1) ^ 2 := by
      calc _ ≤ ((r : ℝ) + 1) ^ ((3 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hmin (by norm_num)
        _ ≤ ((r : ℝ) + 1) ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num)
        _ = ((r : ℝ) + 1) ^ 2 := Real.rpow_two _
    have e2 := cubic_numeric_inequality ((2 * r + k + 1 : ℕ) : ℝ) ((r : ℝ) + 1) (t : ℝ)
      ((CayleySignature.rk48 k r + (2 * r + 2) * t : ℕ) : ℝ) (by positivity) hr1
      (by have : 2 * r + k + 1 + 5 ≤ t := ht5
          exact_mod_cast this)
      (by simp only [CayleySignature.rk48]; push_cast; linarith)
    calc _ ≤ 120 * ((2 * r + k + 1 : ℕ) : ℝ) * ((r : ℝ) + 1) ^ 2 :=
          mul_le_mul_of_nonneg_left e1 (by positivity)
      _ ≤ _ := e2
  have hone : (1 : Matrix (Fin (2 * r + k + 1)) (Fin (2 * r + k + 1)) ℂ) ∈ Formalism.REAL.Kset (CayleySignature.eps48 k r) :=
    ⟨one_mem _, by simp⟩
  have := h30 (2 * r + k + 1) (CayleySignature.eps48 k r) (CayleySignature.lam48 k r v b) hlam H (fun g => σ (P⁻¹ * g * P)) hDS E hE
    (max h h1) hgap hnum 1 X hone hX
  have hq0 : min (PlaceDegreeData.pOf (CayleySignature.eps48 k r)) (PlaceDegreeData.qOf (CayleySignature.eps48 k r)) = r + 1 := by
    rw [hq]; exact min_eq_right (positive_count_of_sign_pattern k r hk)
  rw [one_mul, hq0] at this
  refine this.trans ?_
  unfold PlaceDegreeData.decBound
  apply Real.exp_le_exp.mpr
  have hhs : 0 ≤ Formalism.REAL.hs X := by unfold Formalism.REAL.hs; positivity
  have hm : 0 ≤ min (Formalism.REAL.hs X) (Real.sqrt (Formalism.REAL.hs X) / Real.sqrt (2 * ((r : ℝ) + 1))) :=
    le_min hhs (div_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
  push_cast
  nlinarith [le_max_left h h1]
end CayleySignature
end Formalism.MainNotions
