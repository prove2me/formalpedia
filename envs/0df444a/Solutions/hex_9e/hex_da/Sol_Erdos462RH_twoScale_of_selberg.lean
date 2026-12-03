-- Prove2me | solution 1 for Erdos462RH.twoScale_of_selberg
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:13:35.975979+00:00
-- url     : https://prove2.me/submissions/05421167-6130-434c-a57b-6f13bc3f77d0

import Definitions.hex_e2.hex_08.Def_Erdos462Selberg
import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 800000

private theorem f9_selberg_numeric
    (J : ℝ → ℝ → ℝ)
    (hS : ∀ Y d : ℝ, 10 ^ 13 ≤ Y → 0 < d → d ≤ 1 / 10 ^ 13 →
      J Y d ≤ (25571 / 10000 : ℝ) * d * Y ^ 2 *
        Real.log ((20001 / 10000 : ℝ) / d) ^ 2) :
    ∀ N : ℝ, 9797 * 10 ^ 15 ≤ N →
      ∀ Y ∈ ({2 * N, 2 * N / 3} : Set ℝ),
        J Y (512 * (Real.log N) ^ 2 / N) ≤
          3 * (512 * (Real.log N) ^ 2 / N) * Y ^ 2 * (Real.log N) ^ 2 := by
  intro N hN Y hY
  let B : ℝ := 9797 * 10 ^ 15
  have hBpos : 0 < B := by norm_num [B]
  have hBN : B ≤ N := hN
  have hNpos : 0 < N := hBpos.trans_le hBN
  have hlogB1 : 1 < Real.log B := by
    apply (Real.lt_log_iff_exp_lt hBpos).mpr
    have h := Real.exp_one_lt_three
    norm_num [B]
    linarith
  have hlogBN : Real.log B ≤ Real.log N := Real.log_le_log hBpos hBN
  have hlogN1 : 1 < Real.log N := hlogB1.trans_le hlogBN
  have hlogBupper : Real.log B < (656 / 15 : ℝ) := by
    have hratio := Real.log_le_sub_one_of_pos
      (show 0 < B / (2 : ℝ) ^ 63 by positivity)
    rw [Real.log_div hBpos.ne' (by positivity), Real.log_pow] at hratio
    have htwo := Real.log_two_lt_d9
    norm_num [B] at hratio ⊢
    linarith
  have heB : Real.exp 2 ≤ B := by
    have he1 : 0 < Real.exp 1 := Real.exp_pos 1
    have he3 := Real.exp_one_lt_three
    have he2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    rw [he2]
    norm_num [B]
    nlinarith
  have heN : Real.exp 2 ≤ N := heB.trans hBN
  have hm := Real.log_div_sqrt_antitoneOn heB heN hBN
  have hapos : 0 ≤ Real.log N / Real.sqrt N :=
    div_nonneg (by linarith) (Real.sqrt_nonneg N)
  have hbpos : 0 ≤ Real.log B / Real.sqrt B :=
    div_nonneg (by linarith) (Real.sqrt_nonneg B)
  have hsquare :
      (Real.log N / Real.sqrt N) ^ 2 ≤
        (Real.log B / Real.sqrt B) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (add_nonneg hapos hbpos)]
  simp only [div_pow, Real.sq_sqrt hNpos.le, Real.sq_sqrt hBpos.le] at hsquare
  have hlogBsq : (Real.log B) ^ 2 ≤ (656 / 15 : ℝ) ^ 2 := by
    have hzero : 0 ≤ Real.log B := le_trans (by norm_num : (0 : ℝ) ≤ 1) hlogB1.le
    exact pow_le_pow_left₀ hzero hlogBupper.le 2
  have hdeltaPos : 0 < 512 * (Real.log N) ^ 2 / N := by positivity
  have hdeltaBound : 512 * (Real.log N) ^ 2 / N ≤ 1 / 10 ^ 13 := by
    calc
      512 * (Real.log N) ^ 2 / N = 512 * ((Real.log N) ^ 2 / N) := by ring
      _ ≤ 512 * ((Real.log B) ^ 2 / B) :=
        mul_le_mul_of_nonneg_left hsquare (by norm_num)
      _ ≤ 512 * ((656 / 15 : ℝ) ^ 2 / B) := by
        exact mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right hlogBsq hBpos.le) (by norm_num)
      _ ≤ 1 / 10 ^ 13 := by norm_num [B]
  have hYlarge : (10 : ℝ) ^ 13 ≤ Y := by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hY
    rcases hY with rfl | rfl <;> norm_num at hN ⊢ <;> linarith
  have hquotpos :
      0 < (20001 / 10000 : ℝ) / (512 * (Real.log N) ^ 2 / N) := by positivity
  have hquotone :
      1 ≤ (20001 / 10000 : ℝ) / (512 * (Real.log N) ^ 2 / N) := by
    apply (le_div_iff₀ hdeltaPos).mpr
    norm_num at hdeltaBound ⊢
    linarith
  have hprod : N * (512 * (Real.log N) ^ 2 / N) = 512 * (Real.log N) ^ 2 := by
    rw [mul_div_cancel₀ _ hNpos.ne']
  have hquotN :
      (20001 / 10000 : ℝ) / (512 * (Real.log N) ^ 2 / N) ≤ N := by
    apply (div_le_iff₀ hdeltaPos).mpr
    rw [hprod]
    nlinarith [sq_nonneg (Real.log N - 1)]
  have hlogq0 := Real.log_nonneg hquotone
  have hlogqN := Real.log_le_log hquotpos hquotN
  have hlogqSq :
      Real.log ((20001 / 10000 : ℝ) / (512 * (Real.log N) ^ 2 / N)) ^ 2 ≤
        (Real.log N) ^ 2 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hlogqN)
      (add_nonneg hlogq0 (by linarith : 0 ≤ Real.log N))]
  calc
    J Y (512 * (Real.log N) ^ 2 / N) ≤
        (25571 / 10000 : ℝ) * (512 * (Real.log N) ^ 2 / N) * Y ^ 2 *
          Real.log ((20001 / 10000 : ℝ) / (512 * (Real.log N) ^ 2 / N)) ^ 2 :=
      hS Y _ hYlarge hdeltaPos hdeltaBound
    _ ≤ (25571 / 10000 : ℝ) * (512 * (Real.log N) ^ 2 / N) * Y ^ 2 *
        (Real.log N) ^ 2 := mul_le_mul_of_nonneg_left hlogqSq (by positivity)
    _ ≤ 3 * (512 * (Real.log N) ^ 2 / N) * Y ^ 2 * (Real.log N) ^ 2 := by
      gcongr
      norm_num

-- Specialization of the relative Selberg estimate at the two prime-factor scales.
-- Source: A. Henriksson, Balanced semiprimes in short intervals under the
-- Riemann hypothesis, Section 2, equation (2), hexagon:2611.00808v1.
theorem solution (hS : Erdos462RH.SelbergBound) : Erdos462RH.TwoScaleBound := by
  exact f9_selberg_numeric Erdos462RH.Jtheta hS
