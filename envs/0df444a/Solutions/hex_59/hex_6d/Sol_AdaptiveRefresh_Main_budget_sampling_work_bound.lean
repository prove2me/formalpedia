-- Prove2me | solution 1 for AdaptiveRefresh.Main.budget_sampling_work_bound
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T18:22:55.927611+00:00
-- url     : https://prove2.me/submissions/20ea03e6-c6a1-4f07-83bc-0853161bab51

import Definitions.hex_86.hex_1d.Def_AdaptiveRefresh_Main_BudgetRefresh

open MeasureTheory

open AdaptiveRefresh.Main

private theorem capacity_bits_le_log (m : ℕ) :
    (1 : ℝ) + ((max 2 m).log2 : ℝ) ≤ 2 * logCapacity m := by
  let M := max 2 m
  have hM : 2 ≤ M := le_max_left _ _
  have hpow : (2:ℝ)^M.log2 ≤ (M:ℝ) := by
    exact_mod_cast Nat.log2_self_le (show M ≠ 0 by omega)
  have hlog := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hlog
  have hhalf : (1/2 : ℝ) ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hx := mul_le_mul_of_nonneg_left hhalf (show 0 ≤ (M.log2 : ℝ) by positivity)
  change 1 + (M.log2 : ℝ) ≤ 2*(1+Real.log (M:ℝ))
  linarith

/-- The collector's charged instruction allowance at a refresh is cubic in
the capacity logarithm, with a quadratic inverse-accuracy factor. -/
theorem solution (m K a : ℕ) (η Δ : ℝ)
    (hη : 0 < η) (hu : η ≤ 1/2) (hd : 0 < Δ) :
    let p := budgetSamplingRate K m η Δ
    let threshold := ⌈2 * p * Δ⌉₊ + a*((max 2 m).log2+1)
    (((18 + 18 * (m.log2+1)) * threshold : ℕ) : ℝ) ≤
      (108 * (80000 * K + 2*a + 1) : ℝ) * logCapacity m ^ 3 * η⁻¹ ^ 2 := by
  dsimp only
  let p := budgetSamplingRate K m η Δ
  let b : ℝ := 1 + ((max 2 m).log2 : ℝ)
  let L := logCapacity m
  have hM : 1 ≤ max 2 m := by omega
  have hL : 1 ≤ L := le_add_of_nonneg_right (Real.log_nonneg (by exact_mod_cast hM))
  have hL0 : 0 ≤ L := by linarith
  have hb : b ≤ 2*L := capacity_bits_le_log m
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hep : 2 ≤ η⁻¹ := by rw [inv_eq_one_div]; exact (le_div_iff₀ hη).mpr (by linarith)
  have he2 : 1 ≤ η⁻¹^2 := by nlinarith
  have hp : 0 ≤ p := le_min (by norm_num) (by positivity)
  have hrate : p*Δ ≤ 10000*(K:ℝ)*η⁻¹^2*b^2 := by
    have hx : p ≤ 10^4*(K:ℝ)*Δ⁻¹*η⁻¹^2*b^2 := min_le_right _ _
    calc
      _ ≤ _ := mul_le_mul_of_nonneg_right hx hd.le
      _ = _ := by field_simp [hd.ne']; ring
  have hsample : (⌈2*p*Δ⌉₊ : ℝ) ≤ 80000*(K:ℝ)*η⁻¹^2*L^2+1 := by
    have hceil : (⌈2*p*Δ⌉₊ : ℝ) < 2*p*Δ+1 :=
      Nat.ceil_lt_add_one (by positivity)
    have hsq : b^2 ≤ (2*L)^2 := by gcongr
    have hh := mul_le_mul_of_nonneg_left hsq (show 10000*(K:ℝ)*η⁻¹^2 ≥ 0 by positivity)
    nlinarith
  have hmono : m.log2 ≤ (max 2 m).log2 := by rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right (le_max_right _ _)
  have hcost : (18+18*(((m.log2:ℕ):ℝ)+1)) ≤ 108*L := by
    have hmono' : (m.log2:ℝ) ≤ ((max 2 m).log2:ℝ) := by exact_mod_cast hmono
    dsimp [b] at hb
    linarith
  have hL2 : 1 ≤ L^2 := by nlinarith
  have hLL : L ≤ L^2*η⁻¹^2 := by
    calc
      _ ≤ L^2 := by nlinarith
      _ = L^2*1 := by ring
      _ ≤ _ := by gcongr
  have h1 : 1 ≤ L^2*η⁻¹^2 := by nlinarith
  have hincr : (a:ℝ)*b ≤ (2*a:ℝ)* (L^2*η⁻¹^2) := by
    calc
      _ ≤ (a:ℝ)*(2*L) := by gcongr
      _ = (2*a:ℝ)*L := by ring
      _ ≤ _ := by gcongr
  have hth : (⌈2*p*Δ⌉₊ : ℝ) + a*b ≤ (80000*K+2*a+1:ℝ)*(L^2*η⁻¹^2) := by
    linarith only [hsample, hincr, h1]
  push_cast
  have hbf : ((max 2 m).log2 : ℝ)+1 = b := by dsimp [b]; ring
  rw [hbf]
  change (18+18*(((m.log2:ℕ):ℝ)+1)) * ((⌈2*p*Δ⌉₊ : ℝ)+a*b) ≤ _
  calc
    _ ≤ (108*L)*((80000*K+2*a+1:ℝ)*(L^2*η⁻¹^2)) :=
      mul_le_mul hcost hth (by positivity) (by positivity)
    _ = _ := by dsimp [L]; ring


