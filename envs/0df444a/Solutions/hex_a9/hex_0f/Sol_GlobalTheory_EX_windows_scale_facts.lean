-- Prove2me | solution 1 for GlobalTheory.EX.windows_scale_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:14:36.027238+00:00
-- url     : https://prove2.me/submissions/d9c56c88-d571-4491-a654-8729e5638719

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_52.hex_12.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_PairRowIffQdRows
import Definitions.hex_97.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ScalePolynomialQuantitiesComparisonStatement
import Definitions.hex_d4.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExplicitRanksBasicBoundsLargeScaleStatement
import Definitions.hex_48.hex_f6.Def_Development_AutomorphicArithmetic_CyclotomicBounds_RootsOfUnity_HostTorsionOrderLe
import Definitions.hex_62.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_WindowsOfExplicitParameters
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_e1.hex_8b.Thm_GlobalTheory_T_explicitRanks_basic_bounds_large_scale
import Theorems.hex_21.hex_9d.Thm_GlobalTheory_T_scale_polynomial_quantities_comparison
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
open Formalism.BasicNotions Formalism.BasicNotions.LevelStarExponents Formalism.MainNotions Formalism.MainNotions.Inhab GlobalTheory.EX NumberField
open GlobalTheory GlobalTheory.EX
set_option maxHeartbeats 1000000
namespace GlobalTheory.EX
theorem _root_.solution (eps ch : ℝ) (he : 0 < eps) (he' : eps < 1 / 52) (hch : 402 ≤ ch) :
    ∃ x0 : ℝ, ∀ (s : Scale) (R : Ranks), s.eps = eps → x0 ≤ s.x → RankVal s R →
      (R.k : ℝ) + 5 ≤ s.b' / s.x ∧ (R.m : ℝ) * (h0v s ch : ℝ) ≤ s.b ∧ s.b' ≤ s.b ∧ 6 ≤ s.b ∧
      (R.t : ℝ) ≤ s.x ^ (401 : ℝ) ∧ (R.n : ℝ) * R.N R.m / R.m ≤ s.x ^ (405 : ℝ) := by
  obtain ⟨x1, h1⟩ := GlobalTheory.T.scale_polynomial_quantities_comparison eps (ch + 2) (1 / 2) he (by norm_num)
  obtain ⟨x2, h2⟩ := GlobalTheory.T.explicitRanks_basic_bounds_large_scale eps he he'
  refine ⟨max 6 (max x1 x2), fun s R hs hx hR => ?_⟩
  have hx6 : 6 ≤ s.x := le_trans (le_max_left _ _) hx
  have hx1 : x1 ≤ s.x := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hx
  have hx2 : x2 ≤ s.x := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hx
  obtain ⟨-, -, -, hb', -, hw, -⟩ := h1 s hs hx1
  obtain ⟨hf, hm, hr, hkr, -, -, -, -, -, -, -, -, -, ht, hN, -, -⟩ := h2 s R hs hx2 hR
  have hx0 : 0 < s.x := by linarith
  have hxo : 1 ≤ s.x := by linarith
  have hbpos : 0 < s.b := Real.exp_pos _
  have hb1 : 1 ≤ s.b := Real.one_le_exp (Real.rpow_nonneg hx0.le _)
  have hb'pos : 0 < s.b' := div_pos (mul_pos hx0 hbpos) (Real.exp_pos _)
  have hP1 : 1 ≤ s.x ^ ch := Real.one_le_rpow hxo (by linarith)
  have hP5 : s.x ^ (5 : ℝ) ≤ s.x ^ ch := Real.rpow_le_rpow_of_exponent_le hxo (by linarith)
  have hPe : s.x ^ (ch + 2) = s.x ^ ch * (s.x * s.x) := by
    rw [Real.rpow_add hx0, Real.rpow_two, sq]
  obtain ⟨hw1, -, -⟩ := hw 1 le_rfl (by
    simpa using Real.one_le_rpow hxo (show (0 : ℝ) ≤ 3 by norm_num))
  have hbh : 1 ≤ s.b ^ (1 - 1 / 2 : ℝ) := Real.one_le_rpow hb1 (by norm_num)
  have hw2 : s.x ^ ch * (s.x * s.x) ≤ s.b' / s.x := by
    have e1 : s.w'' 1 = s.b' / s.x := by simp [Scale.w'']
    rw [e1, hPe] at hw1
    have : 0 ≤ s.x ^ ch * (s.x * s.x) := by positivity
    nlinarith
  have hxx : 36 ≤ s.x * s.x := by nlinarith
  have hdiv : s.b' / s.x ≤ s.b' := div_le_self hb'pos.le hxo
  have hbb : s.b' ≤ s.b := by
    rw [hPe] at hb'
    have : 1 ≤ s.x ^ ch * (s.x * s.x) := by nlinarith
    nlinarith
  have hk : (R.k : ℝ) ≤ s.x ^ ch := by
    have : (R.k : ℝ) ≤ R.r := by exact_mod_cast hkr
    linarith
  have hh : (h0v s ch : ℝ) ≤ 4 * s.x ^ ch := by
    have := Nat.ceil_lt_add_one (show 0 ≤ s.x ^ ch by linarith)
    unfold h0v
    push_cast
    linarith
  refine ⟨by nlinarith, ?_, hbb, by nlinarith, ht, ?_⟩
  · have a1 : (R.m : ℝ) * (h0v s ch : ℝ) ≤ s.x * (4 * s.x ^ ch) :=
      mul_le_mul hm hh (Nat.cast_nonneg _) hx0.le
    have a2 : s.x * (4 * s.x ^ ch) ≤ s.x ^ ch * (s.x * s.x) := by
      have : 0 ≤ s.x ^ ch * s.x * (s.x - 4) := by
        apply mul_nonneg (by positivity) (by linarith)
      nlinarith
    linarith
  · have hn : (R.n : ℝ) ≤ s.x ^ (3 : ℝ) := by
      have : (R.n : ℝ) ≤ R.f := by
        have : R.n ≤ R.f := by unfold Ranks.f; omega
        exact_mod_cast this
      linarith
    have hm1 : (1 : ℝ) ≤ R.m := by
      have := R.two_le_m
      exact_mod_cast (by omega : 1 ≤ R.m)
    calc (R.n : ℝ) * R.N R.m / R.m ≤ (R.n : ℝ) * R.N R.m := div_le_self (by positivity) hm1
      _ ≤ s.x ^ (3 : ℝ) * s.x ^ (402 : ℝ) :=
        mul_le_mul hn hN (Nat.cast_nonneg _) (by positivity)
      _ = s.x ^ (405 : ℝ) := by rw [← Real.rpow_add hx0]; norm_num
end GlobalTheory.EX
