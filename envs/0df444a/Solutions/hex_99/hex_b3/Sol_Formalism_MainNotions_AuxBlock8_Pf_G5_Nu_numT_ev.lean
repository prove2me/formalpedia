-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.Nu.numT_ev
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:48:04.32604+00:00
-- url     : https://prove2.me/submissions/d6957d98-7ca8-4ee6-9f6e-f570f9efb825

import Definitions.hex_2b.hex_95.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_SecondConstantNonneg
import Definitions.hex_47.hex_df.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NumData
import Definitions.hex_13.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_ThirdEstimateOfNumericFacts
import Theorems.hex_29.hex_46.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_numeric_ninth_arith
import Theorems.hex_0b.hex_f4.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_two_mul_le_sq
import Theorems.hex_33.hex_b5.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_sixteen_le
import Theorems.hex_d8.hex_79.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_theta_power_bounds
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_ce.hex_4b.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_ev_const
import Theorems.hex_3e.hex_9f.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_ev_log
import Theorems.hex_64.hex_66.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_ev_pow
import Theorems.hex_1e.hex_9a.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_first_bound_arith
import Theorems.hex_b8.hex_99.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_k_le_x_pow_six
import Theorems.hex_ed.hex_43.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_one_le_k
import Theorems.hex_34.hex_4b.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_xpow_le_exp
import Theorems.hex_55.hex_2a.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_Sc_facts
import Theorems.hex_a1.hex_ee.Thm_Formalism_MainNotions_AuxBlock8_Pf_Nm_le_Sc
import Theorems.hex_61.hex_15.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_one_lt_a
import Theorems.hex_64.hex_38.Thm_Formalism_MainNotions_AuxBlock8_Pf_sc_x_pos
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_4c.hex_2f.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_G5_Nu_n1__arith_bc6d24ce3e36
import Theorems.hex_ef.hex_7d.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_sc_b__nonneg_2c11c2965f91
import Theorems.hex_6e.hex_1d.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_sc_w___nonneg_20e004c37e91
import Theorems.hex_7b.hex_5e.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_two_b__le_a_ed509f5ae9ea
import Theorems.hex_fa.hex_99.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_w___le_5b39ce64b586


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G Filter
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
open Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
set_option maxHeartbeats 8000000
namespace Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
theorem _root_.solution (eps : ℝ) (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ x : ℝ in atTop, ∀ (D : D7) (L : SizeData₂ D), L.sc.x = x → L.sc.eps = eps → Formalism.MainNotions.SizesAt L →
      ParameterChoice' D L → NumT D L C := by
  by_cases he : 0 < eps ∧ eps < 1 / 52
  swap
  · refine Filter.Eventually.of_forall fun x D L _ h2 => ?_
    exact absurd ⟨h2 ▸ L.sc.eps_pos, h2 ▸ L.sc.eps_lt⟩ he
  obtain ⟨he0, he1⟩ := he
  have hτ : 0 < 23 * eps / 48 := by positivity
  have F1 := ev_log 14 (23 * eps / 48) hτ
  have F2 := ev_const C (23 * eps / 48) hτ
  have F3 := ev_const 10 (23 * eps / 48) hτ
  have F4 := ev_log 1 eps he0
  have F5 := ev_pow 3 eps 1 (by linarith)
  have F6 := ev_pow 14 (23 * eps / 48) eps (by linarith)
  have F7 := ev_pow 4 (eps / 3) eps (by linarith)
  have F8 := ev_pow 4 (eps / 4) eps (by linarith)
  have F9 := ev_pow 4 (eps / 2) eps (by linarith)
  have WorkedExample := ev_pow 8 0 eps he0
  have LargeParameterEstimates := ev_log 40 (eps / 3) (by positivity)
  have F12 := ev_log (2 * (Real.log 4 * C * (rE eps : ℝ))) 1 one_pos
  have InertPlaceConditions := ev_log (2 * (Real.log 4 * C)) 1 one_pos
  have F14 := ev_log (40 * C) 1 one_pos
  have F15 := ev_log (4 * C) 1 one_pos
  have F16 := ev_pow 120 eps 1 (by linarith)
  have F17 := ev_log 5 1 one_pos
  have F18 := ev_log 400 eps he0
  filter_upwards [F1, F2, F3, F4, F5, F6, F7, F8, F9, WorkedExample, LargeParameterEstimates, F12, InertPlaceConditions, F14, F15, F16, F17, F18,
    eventually_ge_atTop 16, eventually_ge_atTop 120] with x f1 f2 f3 f4 f5 f6 f7 f8 f9 f10 f11 f12 f13 f14 f15 f16 f17 f18 hx16
    hx120 D L hx heps hS P
  subst hx
  subst heps
  have hx0 := sc_x_pos L.sc
  have hx1 := L.sc.one_lt_alt
  have hlx0 : 0 ≤ Real.log L.sc.x := Real.log_nonneg hx1.le
  have hk1 := one_le_k D
  have hk6 := k_le_x_pow_six L hS
  have hk0 : (0 : ℝ) < (D.R.k : ℝ) := by linarith
  obtain ⟨_, hNmSc, hSc100⟩ := Nm_le_Sc P
  obtain ⟨hSN, hSM, hSK, -, -, -, -, hSTT, -, -, -, -, -, hSEta, -, -, hSDel, -⟩ := hS
  unfold Formalism.MainNotions.SizeN Formalism.MainNotions.szTh at hSN
  unfold Formalism.MainNotions.SizeK Formalism.MainNotions.szTh at hSK
  unfold Formalism.MainNotions.SizeTT Formalism.MainNotions.szNst Formalism.MainNotions.szTh at hSTT
  unfold Formalism.MainNotions.SizeEta at hSEta
  unfold Formalism.MainNotions.SizeDel at hSDel
  rw [Real.rpow_one] at f5 f12 f13 f14 f15 f16 f17
  rw [Real.rpow_zero] at f10
  have mono : ∀ u v : ℝ, u ≤ v → L.sc.x ^ u ≤ L.sc.x ^ v := fun u v h => Real.rpow_le_rpow_of_exponent_le hx1.le h
  have nat4 : L.sc.x ^ (4 : ℝ) = L.sc.x ^ 4 := by rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have nat3 : L.sc.x ^ (3 : ℝ) = L.sc.x ^ 3 := by rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have nat2 : L.sc.x ^ (2 : ℝ) = L.sc.x ^ 2 := by rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have nat6 : L.sc.x ^ (6 : ℝ) = L.sc.x ^ 6 := by rw [show (6 : ℝ) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have natA : L.sc.x ^ Scale.A = L.sc.x ^ 26 := by
    unfold Scale.A; rw [show (26 : ℝ) = ((26 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have natA2 : L.sc.x ^ (Scale.A / 2) = L.sc.x ^ 13 := by
    unfold Scale.A; rw [show (26 / 2 : ℝ) = ((13 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hn3 : (D.R.n : ℝ) ≤ L.sc.x ^ 3 := by rw [← nat3]; exact le_trans hSN.2 (mono _ _ (by linarith))
  have hn2 : L.sc.x ^ 2 ≤ (D.R.n : ℝ) := by rw [← nat2]; exact le_trans (mono _ _ (by linarith)) hSN.1
  have hk4 : L.sc.x ^ 4 ≤ (D.R.k : ℝ) := by rw [← nat4]; exact le_trans (mono _ _ (by linarith)) hSK.1
  rw [nat6] at hk6
  have hn0 : (0 : ℝ) < (D.R.n : ℝ) := lt_of_lt_of_le (by positivity) hn2
  have hxe1 : 1 ≤ L.sc.x ^ L.sc.eps := Real.one_le_rpow hx1.le he0.le
  have hb : L.sc.b = Real.exp (L.sc.x ^ L.sc.eps) := rfl
  have hb0 : 0 < L.sc.b := by rw [hb]; exact Real.exp_pos _
  have ha : L.sc.a = L.sc.x * L.sc.b := rfl
  have ha0 : 0 < L.sc.a := by rw [ha]; positivity
  have hax : L.sc.a / L.sc.x = L.sc.b := by rw [ha]; field_simp
  have hXd : L.sc.X' = Real.exp (L.sc.x ^ (L.sc.eps / 3)) := rfl
  have hX0 : 0 < L.sc.X' := by rw [hXd]; exact Real.exp_pos _
  have hX1 : 1 ≤ L.sc.X' := by rw [hXd]; exact Real.one_le_exp (Real.rpow_nonneg hx0.le _)
  have hb'X : L.sc.b' * L.sc.X' = L.sc.x * L.sc.b := by
    unfold Scale.b'; rw [div_mul_cancel₀ _ hX0.ne', ha]
  have hb'0 := sc_b'_nonneg L.sc
  have hXpp : L.sc.X'' D.R.n = L.sc.X' * (L.sc.x * (D.R.n : ℝ)) := by
    unfold Scale.X'' Scale.w'' Scale.b'
    field_simp
  have hlogX : Real.log L.sc.X' = L.sc.x ^ (L.sc.eps / 3) := by rw [hXd, Real.log_exp]

  have hY10 : 10 ≤ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) := f3
  have hY0 : 0 < (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) := Real.exp_pos _
  have pY : ∀ q : ℝ, ∀ M : ℕ, q ≤ L.sc.x ^ M → M ≤ 14 → q ≤ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) := by
    intro q M hq hM
    refine le_trans hq ?_
    rw [← Real.rpow_natCast]
    apply xpow_le_exp _ _ _ hx0
    have : (M : ℝ) ≤ 14 := by exact_mod_cast hM
    exact le_trans (mul_le_mul_of_nonneg_right this hlx0) f1
  have e_eta : L.etaSz ≤ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) :=
    calc L.etaSz ≤ Real.exp (Real.log L.etaSz) := Real.le_exp_log _
      _ ≤ Real.exp (L.sc.x ^ (L.sc.eps / 4)) := Real.exp_le_exp.2 hSEta.2.2.1
      _ ≤ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) := Real.exp_le_exp.2 (mono _ _ (by linarith))
  have hT4 : L.sc.x ^ (L.sc.eps / 4) ≤ (L.sc.x ^ (23 * L.sc.eps / 48)) := mono _ _ (by linarith)
  have e_Del : (D.s.Del : ℝ) ≤ Real.exp ((L.sc.x ^ (23 * L.sc.eps / 48)) / 2) :=
    calc (D.s.Del : ℝ) ≤ Real.exp (Real.log (D.s.Del : ℝ)) := Real.le_exp_log _
      _ ≤ Real.exp (L.sc.x ^ (L.sc.eps / 4) / 2) := Real.exp_le_exp.2 hSDel.2.2.1
      _ ≤ _ := Real.exp_le_exp.2 (by linarith)
  have hDel0 : (0 : ℝ) ≤ (D.s.Del : ℝ) := by
    have h := L.Sc_eq
    by_contra hneg
    have : (D.R.k : ℝ) * (4 * (D.s.Del : ℝ)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hk0.le (by linarith)
    linarith
  have h7 : L.sc.x * L.sc.x ^ 6 ≤ Real.exp ((L.sc.x ^ (23 * L.sc.eps / 48)) / 2) := by
    have : L.sc.x * L.sc.x ^ 6 = L.sc.x ^ ((7 : ℕ) : ℝ) := by rw [Real.rpow_natCast]; ring
    rw [this]
    apply xpow_le_exp _ _ _ hx0
    push_cast
    linarith
  have hcG0 : 0 ≤ cG L := by unfold cG; linarith
  have e_c : cG L ≤ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) :=
    calc cG L = (16 * (D.R.k : ℝ)) * (D.s.Del : ℝ) := by unfold cG; rw [L.Sc_eq]; ring
      _ ≤ (L.sc.x * L.sc.x ^ 6) * Real.exp ((L.sc.x ^ (23 * L.sc.eps / 48)) / 2) :=
          mul_le_mul (mul_le_mul hx16 hk6 hk0.le hx0.le) e_Del hDel0 (by positivity)
      _ ≤ Real.exp ((L.sc.x ^ (23 * L.sc.eps / 48)) / 2) * Real.exp ((L.sc.x ^ (23 * L.sc.eps / 48)) / 2) := mul_le_mul_of_nonneg_right h7 (Real.exp_pos _).le
      _ = (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) := by rw [← Real.exp_add]; congr 1; ring
  have e_Nm : Nm D ≤ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) := by
    have : Nm D ≤ cG L := by unfold Nm cG; linarith
    linarith
  have hNm0 : 0 ≤ Nm D := by unfold Nm; exact Nat.cast_nonneg _
  have e_xn : L.sc.x * (D.R.n : ℝ) ≤ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) := pY _ 4 (le_trans (mul_le_mul_of_nonneg_left hn3 hx0.le) (le_of_eq (by ring))) (by norm_num)
  have e_f : (D.R.f : ℝ) ≤ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) := by
    have hf : (D.R.f : ℝ) = 2 * (D.R.n : ℝ) := by unfold Ranks.f; push_cast; ring
    rw [hf]
    exact le_trans (mul_le_mul_of_nonneg_right (by linarith) hn0.le) e_xn
  have hla : Real.log L.sc.a = Real.log L.sc.x + L.sc.x ^ L.sc.eps := by
    rw [ha, hb, Real.log_mul hx0.ne' (Real.exp_pos _).ne', Real.log_exp]
  have hxY : L.sc.x ≤ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) := pY _ 1 (by rw [pow_one]) (by norm_num)
  have e_la : Real.log L.sc.a ≤ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) := by rw [hla]; linarith
  have hla0 : 0 ≤ Real.log L.sc.a := by rw [hla]; positivity
  have e_la2 : Real.log (2 * L.sc.a) ≤ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) := by
    rw [Real.log_mul (by norm_num) ha0.ne', hla]
    have := Real.log_two_lt_d9
    linarith
  have hla20 : 0 ≤ Real.log (2 * L.sc.a) := Real.log_nonneg (by have := sc_one_lt_a L.sc; linarith)
  have hz100 : 0 < L.sc.x ^ (-100 : ℝ) := Real.rpow_pos_of_pos hx0 _
  have e7 : (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) ^ 7 * L.sc.X' ≤ L.sc.b * L.sc.x ^ (-100 : ℝ) := by
    have hxe : L.sc.x ^ (-100 : ℝ) = Real.exp (-100 * Real.log L.sc.x) := by
      rw [Real.rpow_def_of_pos hx0]; congr 1; ring
    rw [hb, hXd, hxe, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.2
    push_cast
    linarith
  refine ⟨?_, ?_, ?_⟩
  ·
    have hw0 := sc_w''_nonneg L.sc D.R.n
    obtain ⟨hw1, hw2⟩ := w''_le L.sc D.R.n D.R.toFrame.ord_pos
    have hab := two_b'_le_a L.sc
    have hwpos : 0 < L.sc.w'' D.R.n := by
      unfold Scale.w'' Scale.b'; positivity
    have hXw : L.sc.X'' D.R.n * L.sc.w'' D.R.n = L.sc.a := by
      unfold Scale.X''; exact div_mul_cancel₀ _ hwpos.ne'
    have hq : 480 * L.sc.x ^ 2 ≤ (D.R.k : ℝ) * L.sc.x ^ 13 := by
      have h0 : 480 ≤ L.sc.x * L.sc.x := by nlinarith
      have h1 : 480 * L.sc.x ^ 2 ≤ (L.sc.x * L.sc.x) * L.sc.x ^ 2 := mul_le_mul_of_nonneg_right h0 (by positivity)
      have h2 : (L.sc.x * L.sc.x) * L.sc.x ^ 2 = L.sc.x ^ 4 := by ring
      have h3 : L.sc.x ^ 4 ≤ L.sc.x ^ 13 := pow_le_pow_right₀ hx1.le (by norm_num)
      calc 480 * L.sc.x ^ 2 ≤ L.sc.x ^ 4 := by rw [← h2]; exact h1
        _ ≤ 1 * L.sc.x ^ 13 := by rw [one_mul]; exact h3
        _ ≤ _ := mul_le_mul_of_nonneg_right hk1 (pow_pos hx0 13).le
    have hq1 : 1 ≤ (D.R.k : ℝ) * L.sc.x ^ 13 := one_le_mul_of_one_le_of_one_le hk1 (one_le_pow₀ hx1.le)
    have hθ : thW D L.sc = 1 / ((D.R.k : ℝ) * L.sc.x ^ 13) := by unfold thW; rw [natA2]
    have hlg : Real.log (2 * L.sc.X'' D.R.n) ≤ 2 * L.sc.x := by
      rw [hXpp, show 2 * (L.sc.X' * (L.sc.x * (D.R.n : ℝ))) = L.sc.X' * (2 * (L.sc.x * (D.R.n : ℝ))) by ring,
        Real.log_mul hX0.ne' (by positivity), hlogX]
      have h1 : 2 * (L.sc.x * (D.R.n : ℝ)) ≤ L.sc.x ^ ((5 : ℕ) : ℝ) := by
        rw [Real.rpow_natCast]
        have h0 := mul_le_mul_of_nonneg_left hn3 hx0.le
        calc 2 * (L.sc.x * (D.R.n : ℝ)) ≤ L.sc.x * (L.sc.x * L.sc.x ^ 3) :=
              mul_le_mul (by linarith) h0 (by positivity) hx0.le
          _ = L.sc.x ^ 5 := by ring
      have h2 := Real.log_le_log (by positivity) h1
      rw [Real.log_rpow hx0] at h2
      push_cast at h2
      have h3 : L.sc.x ^ (L.sc.eps / 3) ≤ L.sc.x := by
        have := mono (L.sc.eps / 3) 1 (by linarith)
        rwa [Real.rpow_one] at this
      linarith
    have hlg0 : 0 ≤ Real.log (2 * L.sc.X'' D.R.n) := by
      apply Real.log_nonneg
      rw [hXpp]
      have hn1 : (1 : ℝ) ≤ (D.R.n : ℝ) := le_trans (one_le_pow₀ hx1.le) hn2
      have := one_le_mul_of_one_le_of_one_le hX1 (one_le_mul_of_one_le_of_one_le hx1.le hn1)
      linarith
    obtain ⟨hSc1, hSc2⟩ := Sc_facts P
    have hXpp1 : 1 ≤ L.sc.X'' D.R.n := by
      rw [hXpp]
      have hn1 : (1 : ℝ) ≤ (D.R.n : ℝ) := le_trans (one_le_pow₀ hx1.le) hn2
      exact one_le_mul_of_one_le_of_one_le hX1 (one_le_mul_of_one_le_of_one_le hx1.le hn1)
    have h2xY : 2 * L.sc.x ≤ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) :=
      pY _ 2 (two_mul_le_sq _ hx16) (by norm_num)
    have hz16 : L.sc.x ^ (-16 : ℝ) = (L.sc.x ^ 16)⁻¹ := by
      rw [Real.rpow_neg hx0.le, show (16 : ℝ) = ((16 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    have hn1' : (1 : ℝ) ≤ (D.R.n : ℝ) := le_trans (one_le_pow₀ hx1.le) hn2
    have hXpp16 : 16 ≤ L.sc.X'' D.R.n := by
      rw [hXpp]; exact sixteen_le _ _ _ hX1 hx16 hn1'
    obtain ⟨hθ0, hr1, hr2⟩ := theta_power_bounds L.sc.x (D.R.k : ℝ) (thW D L.sc) (L.sc.X'' D.R.n) hx16 hk4 hθ hXpp16
    rw [← hz16] at hr1 hr2
    have e7a : (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) ^ 7 * L.sc.X' ≤ L.sc.a * L.sc.x ^ (-16 : ℝ) := by
      refine le_trans e7 ?_
      have h1 : L.sc.b ≤ L.sc.a := by rw [ha]; exact le_mul_of_one_le_left hb0.le hx1.le
      exact mul_le_mul h1 (mono _ _ (by norm_num)) hz100.le ha0.le
    unfold thS
    exact numeric_ninth_arith _ _ _ _ L.sc.a L.sc.x L.Sc (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) L.sc.X' _ hXw
      hθ0 (by rw [hθ, div_le_one (by linarith)]; exact hq1) hlg0 hlg (le_trans hlg h2xY)
      (by linarith) hx0 hr1 hr2 (by linarith)
      (by unfold cG at e_c; linarith) hY10 hXpp1
      (by rw [hXpp]; exact mul_le_mul_of_nonneg_left e_xn hX0.le) hX0.le e7a
  ·
    rw [hXpp]
    unfold c1
    exact first_bound_arith C (cG L) L.etaSz _ _ _ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) _ hC hcG0 L.etaSz_pos.le hla20 (by positivity) f2 e_c e_eta e_la2 e_xn
      hX1 hY10 e7
  ·
    rw [hXpp]
    unfold cfl
    exact n1'_arith C _ (Nm D) _ _ _ (Real.exp (L.sc.x ^ (23 * L.sc.eps / 48))) _ hC (Nat.cast_nonneg _) hNm0 hla0 (by positivity) f2 e_f e_Nm e_la e_xn
      hX1 hY10 e7
end Formalism.MainNotions.AuxBlock8.Pf.G5.Nu
