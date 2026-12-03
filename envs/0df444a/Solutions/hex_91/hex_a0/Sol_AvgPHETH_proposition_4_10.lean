-- Prove2me | solution 1 for AvgPHETH.proposition_4_10
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-03T01:27:58.49655+00:00
-- url     : https://prove2.me/submissions/1957c8f5-e4a7-401f-945e-f5ef8ec8bf81

import Mathlib
import Definitions.hex_17.hex_d5.Def_AvgPHETH_LDown


open Filter
open scoped Topology
set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem polylog_le_sqrt (k : ℕ) {a : ℝ} (ha : 0 < a) :
    ∀ᶠ n : ℕ in atTop, Real.logb 2 (n : ℝ) ^ k ≤ a * Real.sqrt (n : ℝ) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hp := isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)
  have hnat := (hp.comp_tendsto (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop)).def
    (mul_pos ha (pow_pos hlog2 k))
  filter_upwards [hnat, eventually_ge_atTop 2] with n hn hn2
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
  have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg hn1
  have hn0 : (0 : ℝ) ≤ n := by positivity
  have hraw : Real.log (n : ℝ) ^ k ≤ (a * Real.log 2 ^ k) * Real.sqrt (n : ℝ) := by
    simpa only [Function.comp_apply, Real.rpow_natCast, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hlog k),
      abs_of_nonneg (Real.rpow_nonneg hn0 (1 / 2)), ← Real.sqrt_eq_rpow,
      abs_of_nonneg (Real.sqrt_nonneg (n : ℝ))] using hn
  rw [Real.logb, div_pow, div_le_iff₀ (pow_pos hlog2 k)]
  calc
    Real.log (n : ℝ) ^ k ≤ (a * Real.log 2 ^ k) * Real.sqrt (n : ℝ) := hraw
    _ = a * Real.sqrt (n : ℝ) * Real.log 2 ^ k := by ring


private theorem log_savings_comparable (k : ℕ) (m : ℕ → ℕ) {a A : ℝ}
    (ha : 0 < a) (hA : 0 < A)
    (hm : ∀ᶠ n : ℕ in atTop,
      a * (n : ℝ) / Real.logb 2 (n : ℝ) ^ k ≤ (m n : ℝ) ∧
      (m n : ℝ) ≤ A * (n : ℝ) / Real.logb 2 (n : ℝ) ^ k) :
    ∀ᶠ n : ℕ in atTop,
      0 < Real.logb 2 (n : ℝ) ∧ 0 < Real.logb 2 (m n : ℝ) ∧
      Real.logb 2 (n : ℝ) / 2 ≤ Real.logb 2 (m n : ℝ) ∧
      Real.logb 2 (m n : ℝ) ≤ 2 * Real.logb 2 (n : ℝ) := by
  have hAn : ∀ᶠ n : ℕ in atTop, A ≤ (n : ℝ) :=
    (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop).eventually
      (eventually_ge_atTop A)
  filter_upwards [hm, polylog_le_sqrt k ha, hAn, eventually_ge_atTop 2] with n hmn hpoly hAn hn2
  have hn2r : (2 : ℝ) ≤ n := by exact_mod_cast hn2
  have hnpos : (0 : ℝ) < n := by linarith
  have hn0 : (0 : ℝ) ≤ n := hnpos.le
  have hlpos : 0 < Real.logb 2 (n : ℝ) := Real.logb_pos (by norm_num) (by linarith)
  have hl1 : 1 ≤ Real.logb 2 (n : ℝ) := by
    have h := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) (by norm_num : (0 : ℝ) < 2) hn2r
    simpa only [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)] using h
  have hlpow : 0 < Real.logb 2 (n : ℝ) ^ k := pow_pos hlpos k
  have hlpow1 : (1 : ℝ) ≤ Real.logb 2 (n : ℝ) ^ k := one_le_pow₀ hl1
  have hsq : Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ) = (n : ℝ) := Real.mul_self_sqrt hn0
  have hsqrtm : Real.sqrt (n : ℝ) ≤ (m n : ℝ) := by
    apply le_trans ((le_div_iff₀ hlpow).2 ?_) hmn.1
    calc
      Real.sqrt (n : ℝ) * Real.logb 2 (n : ℝ) ^ k ≤
          Real.sqrt (n : ℝ) * (a * Real.sqrt (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hpoly (Real.sqrt_nonneg _)
      _ = a * (Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) := by ring
      _ = a * (n : ℝ) := by rw [hsq]
  have hmpos : 0 < (m n : ℝ) := lt_of_lt_of_le (Real.sqrt_pos.2 hnpos) hsqrtm
  have hmsq : (m n : ℝ) ≤ (n : ℝ) ^ 2 := calc
    (m n : ℝ) ≤ A * (n : ℝ) / Real.logb 2 (n : ℝ) ^ k := hmn.2
    _ ≤ A * (n : ℝ) := div_le_self (by positivity) hlpow1
    _ ≤ (n : ℝ) * (n : ℝ) := mul_le_mul_of_nonneg_right hAn hn0
    _ = (n : ℝ) ^ 2 := by ring
  have hlow := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2)
    (Real.sqrt_pos.2 hnpos) hsqrtm
  rw [Real.sqrt_eq_rpow, Real.logb_rpow_eq_mul_logb_of_pos hnpos] at hlow
  have hhigh := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hmpos hmsq
  rw [Real.logb_pow] at hhigh
  norm_num at hhigh
  refine ⟨hlpos, ?_, ?_, hhigh⟩
  · linarith
  · linarith


private theorem numeric_compose (k k' : ℕ) (m ℓ : ℕ → ℕ) {a A b B : ℝ}
    (ha : 0 < a) (hA : 0 < A) (hb : 0 < b) (hB : 0 < B)
    (hm : ∀ᶠ n : ℕ in atTop,
      a * (n : ℝ) / Real.logb 2 (n : ℝ) ^ k ≤ (m n : ℝ) ∧
      (m n : ℝ) ≤ A * (n : ℝ) / Real.logb 2 (n : ℝ) ^ k)
    (hℓ : ∀ᶠ n : ℕ in atTop,
      b * (m n : ℝ) / Real.logb 2 (m n : ℝ) ^ k' ≤ (ℓ n : ℝ) ∧
      (ℓ n : ℝ) ≤ B * (m n : ℝ) / Real.logb 2 (m n : ℝ) ^ k') :
    ∀ᶠ n : ℕ in atTop,
      (b * a / (2 : ℝ) ^ k') * (n : ℝ) / Real.logb 2 (n : ℝ) ^ (k + k') ≤ (ℓ n : ℝ) ∧
      (ℓ n : ℝ) ≤ (B * A * (2 : ℝ) ^ k') * (n : ℝ) / Real.logb 2 (n : ℝ) ^ (k + k') := by
  filter_upwards [hm, hℓ, log_savings_comparable k m ha hA hm] with n hmn hℓn hlogs
  let X : ℝ := Real.logb 2 (n : ℝ)
  let Y : ℝ := Real.logb 2 (m n : ℝ)
  have hX : 0 < X := hlogs.1
  have hY : 0 < Y := hlogs.2.1
  have hlow : X / 2 ≤ Y := hlogs.2.2.1
  have hhigh : Y ≤ 2 * X := hlogs.2.2.2
  have hK : 0 < X ^ k := pow_pos hX k
  have hK' : 0 < X ^ k' := pow_pos hX k'
  have hR : 0 < Y ^ k' := pow_pos hY k'
  have hD : 0 < (2 : ℝ) ^ k' := pow_pos (by norm_num) k'
  have hden : 0 < X ^ k * X ^ k' := mul_pos hK hK'
  have hℓ0 : 0 ≤ (ℓ n : ℝ) := by positivity
  have hYpow : Y ^ k' ≤ (2 : ℝ) ^ k' * X ^ k' := by
    have h := pow_le_pow_left₀ hY.le hhigh k'
    simpa only [mul_pow] using h
  have hXpow : X ^ k' ≤ (2 : ℝ) ^ k' * Y ^ k' := by
    have hxy : X ≤ 2 * Y := by linarith
    have h := pow_le_pow_left₀ hX.le hxy k'
    simpa only [mul_pow] using h
  have hmlo : a * (n : ℝ) ≤ (m n : ℝ) * X ^ k := (div_le_iff₀ hK).1 hmn.1
  have hmhi : (m n : ℝ) * X ^ k ≤ A * (n : ℝ) := (le_div_iff₀ hK).1 hmn.2
  have hℓlo : b * (m n : ℝ) ≤ (ℓ n : ℝ) * Y ^ k' := (div_le_iff₀ hR).1 hℓn.1
  have hℓhi : (ℓ n : ℝ) * Y ^ k' ≤ B * (m n : ℝ) := (le_div_iff₀ hR).1 hℓn.2
  change (b * a / (2 : ℝ) ^ k') * (n : ℝ) / X ^ (k + k') ≤ (ℓ n : ℝ) ∧
    (ℓ n : ℝ) ≤ (B * A * (2 : ℝ) ^ k') * (n : ℝ) / X ^ (k + k')
  constructor
  · rw [pow_add, div_le_iff₀ hden, div_mul_eq_mul_div, div_le_iff₀ hD]
    calc
      b * a * (n : ℝ) = b * (a * (n : ℝ)) := by ring
      _ ≤ b * ((m n : ℝ) * X ^ k) := mul_le_mul_of_nonneg_left hmlo hb.le
      _ = (b * (m n : ℝ)) * X ^ k := by ring
      _ ≤ ((ℓ n : ℝ) * Y ^ k') * X ^ k := mul_le_mul_of_nonneg_right hℓlo hK.le
      _ = (ℓ n : ℝ) * (X ^ k * Y ^ k') := by ring
      _ ≤ (ℓ n : ℝ) * (X ^ k * ((2 : ℝ) ^ k' * X ^ k')) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hYpow hK.le) hℓ0
      _ = (ℓ n : ℝ) * (X ^ k * X ^ k') * (2 : ℝ) ^ k' := by ring
  · rw [pow_add, le_div_iff₀ hden]
    calc
      (ℓ n : ℝ) * (X ^ k * X ^ k') ≤ (ℓ n : ℝ) * (X ^ k * ((2 : ℝ) ^ k' * Y ^ k')) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hXpow hK.le) hℓ0
      _ = ((ℓ n : ℝ) * Y ^ k') * X ^ k * (2 : ℝ) ^ k' := by ring
      _ ≤ (B * (m n : ℝ)) * X ^ k * (2 : ℝ) ^ k' :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hℓhi hK.le) hD.le
      _ = B * ((m n : ℝ) * X ^ k) * (2 : ℝ) ^ k' := by ring
      _ ≤ B * (A * (n : ℝ)) * (2 : ℝ) ^ k' :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmhi hB.le) hD.le
      _ = (B * A * (2 : ℝ) ^ k') * (n : ℝ) := by ring

theorem solution (k k' : ℕ) (m ℓ : ℕ → ℕ)
    (hm : m ∈ AvgPHETH.LDown k id) (hℓ : ℓ ∈ AvgPHETH.LDown k' m) :
    ℓ ∈ AvgPHETH.LDown (k + k') id := by
  rcases hm with ⟨hm2, _, a, A, ha, hA, N, hmN⟩
  rcases hℓ with ⟨_, hpℓ, b, B, hb, hB, M, hℓM⟩
  refine ⟨hm2, hpℓ, b * a / (2 : ℝ) ^ k', B * A * (2 : ℝ) ^ k', by positivity, by positivity, ?_⟩
  apply Filter.eventually_atTop.1
  exact numeric_compose k k' m ℓ ha hA hb hB
    (Filter.eventually_atTop.2 ⟨N, hmN⟩) (Filter.eventually_atTop.2 ⟨M, hℓM⟩)

