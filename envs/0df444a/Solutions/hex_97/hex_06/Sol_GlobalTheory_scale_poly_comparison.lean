-- Prove2me | solution 1 for GlobalTheory.scale_poly_comparison
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T08:28:15.463066+00:00
-- url     : https://prove2.me/submissions/7b45f977-e746-49cd-b1a8-b1185decd08f

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_6d.hex_77.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LogAddRpowMulLogPowLeRpow
import Definitions.hex_ad.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ScalePolynomialQuantitiesComparison
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_eb.hex_fe.Thm_GlobalTheory_log_add_rpow_mul_log_pow_le_rpow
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
open Formalism.BasicNotions Formalism.MainNotions
open GlobalTheory
namespace GlobalTheory
namespace _root_.GlobalTheory
theorem _root_.solution : ∀ eps c κ : ℝ, 0 < eps → 0 < κ → ∃ x0 : ℝ, ∀ s : _root_.Formalism.BasicNotions.Scale, s.eps = eps → x0 ≤ s.x → s.x ^ c ≤ Real.exp (s.x ^ (s.eps / 8)) ∧ s.x ^ c ≤ s.X' ^ κ ∧ s.x ^ c * s.X' ≤ s.b ^ κ ∧ s.b' * s.x ^ c ≤ s.b ∧ s.b ^ (1 - κ) * s.x ^ c ≤ s.b' ∧ (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ s.x ^ (3 : ℝ) → s.b ^ (1 - κ) * s.x ^ c ≤ s.w'' n ∧ s.w'' n ≤ s.b' ∧ s.X'' n = s.x * n * s.X') ∧ Real.exp (c * s.x ^ (s.eps / 5) * Real.log s.x ^ 2) * s.x ^ c ≤ s.X' ^ κ := by
  intro eps c κ heps hκ
  obtain ⟨x1, h1⟩ := _root_.GlobalTheory.log_add_rpow_mul_log_pow_le_rpow 0 (eps / 8) c 0 1 0 le_rfl
    (by positivity) one_pos
  obtain ⟨x2, h2⟩ := _root_.GlobalTheory.log_add_rpow_mul_log_pow_le_rpow 0 (eps / 3) c 0 κ 0 le_rfl
    (by positivity) hκ
  obtain ⟨x3, h3⟩ := _root_.GlobalTheory.log_add_rpow_mul_log_pow_le_rpow (eps / 3) eps (c + 3) 1 κ 0
    (by positivity) (by linarith) hκ
  obtain ⟨x4, h4⟩ := _root_.GlobalTheory.log_add_rpow_mul_log_pow_le_rpow 0 (eps / 3) (c + 1) 0 1 0 le_rfl
    (by positivity) one_pos
  obtain ⟨x5, h5⟩ := _root_.GlobalTheory.log_add_rpow_mul_log_pow_le_rpow (eps / 5) (eps / 3) |c| |c| κ 2
    (by positivity) (by linarith) hκ
  refine ⟨max (max (max x1 x2) (max x3 x4)) x5, ?_⟩
  intro s hs hx
  subst hs
  have ht : 1 < s.x := s.one_lt_alt
  have ht0 : 0 < s.x := by linarith
  have hlog : 0 ≤ Real.log s.x := Real.log_nonneg ht.le
  have g1 := h1 s.x (le_trans (by simp) hx)
  have g2 := h2 s.x (le_trans (by simp) hx)
  have g3 := h3 s.x (le_trans (by simp) hx)
  have g4 := h4 s.x (le_trans (by simp) hx)
  have g5 := h5 s.x (le_trans (by simp) hx)
  simp only [Real.rpow_zero, pow_zero, mul_one, zero_mul, add_zero, one_mul] at g1 g2 g3 g4
  have hxc : s.x ^ c = Real.exp (Real.log s.x * c) := Real.rpow_def_of_pos ht0 c
  have hX' : s.X' = Real.exp (s.x ^ (s.eps / 3)) := by unfold _root_.Formalism.BasicNotions.Scale.X'; rfl
  have hb : s.b = Real.exp (s.x ^ s.eps) := by unfold _root_.Formalism.BasicNotions.Scale.b _root_.Formalism.BasicNotions.Scale.L; rfl
  have hb'def : s.b' = s.x * s.b / s.X' := by unfold _root_.Formalism.BasicNotions.Scale.b' _root_.Formalism.BasicNotions.Scale.a; rfl
  have hb' : s.b' = Real.exp (Real.log s.x + s.x ^ s.eps - s.x ^ (s.eps / 3)) := by
    rw [hb'def, hb, hX', Real.exp_sub, Real.exp_add, Real.exp_log ht0]
  have hw : ∀ n : ℕ, s.w'' n = s.b' / (s.x * n) := fun n => by unfold _root_.Formalism.BasicNotions.Scale.w''; rfl
  have hX'' : ∀ n : ℕ, s.X'' n = s.x * s.b / s.w'' n := fun n => by
    unfold _root_.Formalism.BasicNotions.Scale.X'' _root_.Formalism.BasicNotions.Scale.a; rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hxc]
    exact Real.exp_le_exp.2 (by linarith)
  · rw [hxc, hX', ← Real.exp_mul]
    exact Real.exp_le_exp.2 (by linarith)
  · rw [hxc, hX', hb, ← Real.exp_mul, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  · rw [hb', hxc, hb, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
  · rw [hb, ← Real.exp_mul, hxc, ← Real.exp_add, hb']
    exact Real.exp_le_exp.2 (by nlinarith)
  · intro n hn hnx
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    refine ⟨?_, ?_, ?_⟩
    · rw [hw, le_div_iff₀ (by positivity), hb, ← Real.exp_mul, hxc]
      calc Real.exp (s.x ^ s.eps * (1 - κ)) * Real.exp (Real.log s.x * c) * (s.x * n)
          ≤ Real.exp (s.x ^ s.eps * (1 - κ)) * Real.exp (Real.log s.x * c) *
              (s.x * s.x ^ (3 : ℝ)) := by gcongr
        _ = Real.exp (s.x ^ s.eps * (1 - κ) + Real.log s.x * c +
              (Real.log s.x + Real.log s.x * 3)) := by
            rw [Real.rpow_def_of_pos ht0 3, Real.exp_add, Real.exp_add, Real.exp_add,
              Real.exp_log ht0]
        _ ≤ s.b' := by
            rw [hb']
            exact Real.exp_le_exp.2 (by nlinarith)
    · rw [hw]
      have hpos : 0 ≤ s.b' := by rw [hb']; positivity
      exact div_le_self hpos (one_le_mul_of_one_le_of_one_le ht.le hn')
    · have hn0 : (n : ℝ) ≠ 0 := by positivity
      have hbne : s.b ≠ 0 := by rw [hb]; positivity
      have hX'ne : s.X' ≠ 0 := by rw [hX']; positivity
      rw [hX'', hw, hb'def]
      field_simp
  · have hY : 0 ≤ s.x ^ (s.eps / 5) * Real.log s.x ^ 2 := by positivity
    have hA : c * (s.x ^ (s.eps / 5) * Real.log s.x ^ 2) ≤
        |c| * (s.x ^ (s.eps / 5) * Real.log s.x ^ 2) :=
      mul_le_mul_of_nonneg_right (le_abs_self c) hY
    have hB : c * Real.log s.x ≤ |c| * Real.log s.x :=
      mul_le_mul_of_nonneg_right (le_abs_self c) hlog
    have habs : 0 ≤ |c| := abs_nonneg c
    rw [hxc, hX', ← Real.exp_mul, ← Real.exp_add]
    exact Real.exp_le_exp.2 (by nlinarith)
end _root_.GlobalTheory
end GlobalTheory
