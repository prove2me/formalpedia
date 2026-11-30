-- Prove2me | solution 1 for Formalism.MainNotions.G.WittFrameLocaliserOrders.one_le_tops_log_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:39:47.460145+00:00
-- url     : https://prove2.me/submissions/337889fa-648a-4fd1-849b-8ae996eb17c7

import Definitions.hex_a4.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_SourceCleaning
import Definitions.hex_c2.hex_39.Def_Formalism_PolynomialDimension_DetMulEqSumAdjugate
import Definitions.hex_d6.hex_41.Def_Formalism_SubspaceCounting_ChoiceOfTopsRefined
import Definitions.hex_14.hex_35.Def_Formalism_GrowthSums_LemmaATwoFactList
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_ee.hex_26.Def_Formalism_SharpRestriction_GrowthBounds_WittFrameLocaliserOrders
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open MvPolynomial Finset Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.WittFrameLocaliserOrders
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning
namespace Formalism.MainNotions.G.WittFrameLocaliserOrders
theorem _root_.solution (C : ℝ) (hC : 1 ≤ C) (p r N k n' G' a c0 c'' cStar : ℕ) (Y Dd : ℝ) (hp : 2 ≤ p) (hr : 1 ≤ r)
    (hN : 1 ≤ N) (hk : 1 ≤ k) (hG : 1 ≤ G') (hY : 1 ≤ Y)
    (g8 : (C + 1) * (N : ℝ) * (k : ℝ) ^ 2 * Real.logb p a ≤ Dd) (g9 : 8 * (Dd + 1) ≤ (cStar : ℝ))
    (g10 : C * (k : ℝ) ^ 3 * (r : ℝ) ^ 2 * N * ((p : ℝ) ^ G') ^ 5 *
      ((cStar : ℝ) + ((r : ℝ) * N * c0 + 2 * r * n' * c'')) * Y ≤ a) :
    1 ≤ (N : ℝ) * (k : ℝ) ^ 2 * Real.logb p a := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hr' : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hlog0 : 0 ≤ Real.logb p a := by
    unfold Real.logb
    exact div_nonneg (Real.log_natCast_nonneg a) (Real.log_natCast_nonneg p)
  have hD0 : 0 ≤ Dd := by
    refine le_trans ?_ g8
    exact mul_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by positivity)) hlog0
  have hom : (0 : ℝ) ≤ (r : ℝ) * N * c0 + 2 * r * n' * c'' := by positivity
  have hc : (1 : ℝ) ≤ (cStar : ℝ) + ((r : ℝ) * N * c0 + 2 * r * n' * c'') := by linarith
  have hQ : (p : ℝ) ≤ ((p : ℝ) ^ G') ^ 5 := by
    rw [← pow_mul]
    calc (p : ℝ) = (p : ℝ) ^ 1 := (pow_one _).symm
      _ ≤ (p : ℝ) ^ (G' * 5) := pow_le_pow_right₀ (by linarith) (by omega)
  have a1 : (1 : ℝ) ≤ C * (k : ℝ) ^ 3 * (r : ℝ) ^ 2 * N :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le hC (one_le_pow₀ hk')) (one_le_pow₀ hr')) hN'
  have hQ0 : (0 : ℝ) ≤ ((p : ℝ) ^ G') ^ 5 := by positivity
  have a2 : (p : ℝ) ≤ C * (k : ℝ) ^ 3 * (r : ℝ) ^ 2 * N * ((p : ℝ) ^ G') ^ 5 :=
    le_trans hQ (le_mul_of_one_le_left hQ0 a1)
  have a20 : (0 : ℝ) ≤ C * (k : ℝ) ^ 3 * (r : ℝ) ^ 2 * N * ((p : ℝ) ^ G') ^ 5 := by linarith
  have a3 : (p : ℝ) ≤ C * (k : ℝ) ^ 3 * (r : ℝ) ^ 2 * N * ((p : ℝ) ^ G') ^ 5 *
      ((cStar : ℝ) + ((r : ℝ) * N * c0 + 2 * r * n' * c'')) :=
    le_trans a2 (le_mul_of_one_le_right a20 hc)
  have a30 : (0 : ℝ) ≤ C * (k : ℝ) ^ 3 * (r : ℝ) ^ 2 * N * ((p : ℝ) ^ G') ^ 5 *
      ((cStar : ℝ) + ((r : ℝ) * N * c0 + 2 * r * n' * c'')) := by linarith
  have hpa : (p : ℝ) ≤ a := le_trans (le_trans a3 (le_mul_of_one_le_right a30 hY)) g10
  have hlog1 : 1 ≤ Real.logb p a := by
    rw [Real.le_logb_iff_rpow_le (by linarith) (by linarith)]
    simpa using hpa
  exact one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hN' (one_le_pow₀ hk')) hlog1
end Formalism.MainNotions.G.WittFrameLocaliserOrders
