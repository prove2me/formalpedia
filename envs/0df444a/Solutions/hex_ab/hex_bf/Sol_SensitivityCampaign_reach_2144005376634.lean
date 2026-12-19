-- Prove2me | solution 1 for SensitivityCampaign.reach_2144005376634
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T15:08:23.217871+00:00
-- url     : https://prove2.me/submissions/765bf2ba-ba05-4aac-9a08-a421386e00f1

import Mathlib
import Definitions.hex_03.hex_e4.Def_SensitivityCampaign
import Theorems.hex_d9.hex_a7.Thm_SensitivityCampaign_unary2144_log_rate
open OAI.Paper320
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096
open Real
private lemma bound_two : log 2 ≤ 0.693147180559946 := by
  have h := Real.log_div_le_sum_range_add (x := ((1:ℝ)/3)) (by norm_num) (by norm_num) 17
  rw [show (1+((1:ℝ)/3))/(1-((1:ℝ)/3)) = 2 by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]
private lemma bound_bb : 0.56771842719033 ≤ log (2345073504473219989568938302148612225 / 2^120) := by
  have h := Real.sum_range_le_log_div (x := ((1015845508688304116665131241868267649:ℝ)/3674301500258135862472745362428956801)) (by norm_num) (by norm_num) 14
  rw [show (1+((1015845508688304116665131241868267649:ℝ)/3674301500258135862472745362428956801))/(1-((1015845508688304116665131241868267649:ℝ)/3674301500258135862472745362428956801)) = (2345073504473219989568938302148612225 / 2^120) by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]
private lemma bound_rr : log (91970773266826239 / 2^56) ≤ 0.24400512824889 := by
  have h := Real.log_div_le_sum_range_add (x := ((19913179228898303:ℝ)/164028367304754175)) (by norm_num) (by norm_num) 9
  rw [show (1+((19913179228898303:ℝ)/164028367304754175))/(1-((19913179228898303:ℝ)/164028367304754175)) = (91970773266826239 / 2^56) by norm_num] at h
  norm_num [Finset.sum_range_succ] at h
  linarith only [h]
private lemma rate : (2.144005376634:ℝ) ≤
    log 2345073504473219989568938302148612225 / log 91970773266826239 := by
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 91970773266826239))).2
  have hb := bound_bb
  have hr := bound_rr
  rw [Real.log_div (by norm_num) (by norm_num),Real.log_pow] at hb hr
  norm_num only [Nat.cast_ofNat] at hb hr
  linarith only [hb,hr,bound_two]

theorem solution : SensitivityCampaign.AchievesExponent (2.144005376634 : ℝ) := by
  intro ε hε S hS
  obtain ⟨n,f,hf,hb⟩ := SensitivityCampaign.unary2144_log_rate ε hε S hS
  refine ⟨n,f,hf,le_trans ?_ hb⟩
  apply Real.rpow_le_rpow_of_exponent_le
  · exact_mod_cast (show 1 ≤ sensitivity f by omega)
  · exact sub_le_sub_right rate ε
