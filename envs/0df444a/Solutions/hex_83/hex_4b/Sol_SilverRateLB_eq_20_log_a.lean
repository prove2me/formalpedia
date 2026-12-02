-- Prove2me | solution 1 for SilverRateLB.eq_20_log_a
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T02:48:33.941161+00:00
-- url     : https://prove2.me/submissions/7d21ed79-cc9a-40ee-aee3-0c548e80569d

import Mathlib
import Definitions.hex_af.hex_4c.Def_SilverRateLB_pSil
import Definitions.hex_80.hex_09.Def_SilverRateLB_aOf
import Definitions.hex_4c.hex_54.Def_SilverRateLB_V
import Definitions.hex_af.hex_4c.Def_SilverRateLB_pSil
import Definitions.hex_80.hex_09.Def_SilverRateLB_aOf

section
namespace SilverRateLB.Dev.Common
open SilverRateLB

lemma one_le_pSil : 1 ≤ pSil := by
  unfold pSil
  rw [Real.le_logb_iff_rpow_le (by norm_num) (by positivity), Real.rpow_one]
  have : (1 : ℝ) ≤ Real.sqrt 2 := by
    have := Real.sqrt_le_sqrt (show (1 : ℝ) ≤ 2 by norm_num)
    simpa using this
  linarith

lemma pSil_le : pSil ≤ 7 / 5 := by
  unfold pSil
  rw [Real.logb_le_iff_le_rpow (by norm_num) (by positivity)]
  have hs : Real.sqrt 2 ≤ 3 / 2 := by
    rw [Real.sqrt_le_left (by norm_num)]; norm_num
  have h5 : (1 + Real.sqrt 2) ^ 5 ≤ ((2 : ℝ) ^ ((7 : ℝ) / 5)) ^ 5 := by
    have e : ((2 : ℝ) ^ ((7 : ℝ) / 5)) ^ 5 = 2 ^ 7 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      norm_num
    rw [e]
    calc (1 + Real.sqrt 2) ^ 5 ≤ (5 / 2) ^ 5 := by
          apply pow_le_pow_left₀ (by positivity); linarith
      _ ≤ 2 ^ 7 := by norm_num
  exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) h5

lemma aOf_ge (ε γ : ℝ) : 2 ≤ aOf ε γ := le_max_left _ _

end SilverRateLB.Dev.Common
end

section
namespace SilverRateLB.Dev.E20
open SilverRateLB

lemma bound (η : ℝ) (hη0 : 0 < η) (hη : η ≤ 1 / 10) :
    Real.log (aOf ((η / 16) ^ (pSil + η)) (η / 4)) ≤ 45 * η⁻¹ * Real.log (1 / η) := by
  set p := pSil + η with hp
  have h1p : 1 ≤ p := by have := Common.one_le_pSil; linarith
  have hp2 : p ≤ 3 / 2 := by have := Common.pSil_le; linarith
  set ε := (η / 16) ^ p with hε
  set γ := η / 4 with hγ
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hγ0 : 0 < γ := by rw [hγ]; positivity
  have hε1 : ε ≤ η / 16 := by
    rw [hε]
    calc (η / 16) ^ p ≤ (η / 16) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge (by positivity) (by linarith) h1p
      _ = η / 16 := Real.rpow_one _
  have hε2 : ε ≤ 1 / 160 := by linarith
  -- c
  have hc1 : 1 < cOf ε γ := by
    unfold cOf; rw [Real.lt_sqrt (by norm_num)]; nlinarith [sq_nonneg ε]
  have hc2 : cOf ε γ ≤ 11 / 10 := by
    unfold cOf; rw [Real.sqrt_le_left (by norm_num)]; nlinarith [sq_nonneg ε]
  -- R
  have hR1 : 1 ≤ ROf ε γ := by
    unfold ROf; apply Real.le_sqrt_of_sq_le; nlinarith [sq_nonneg ε]
  have hR2 : ROf ε γ ≤ 2 := by
    unfold ROf; rw [Real.sqrt_le_left (by norm_num)]; nlinarith [sq_nonneg ε]
  generalize hc : cOf ε γ = c at hc1 hc2
  generalize hR : ROf ε γ = R at hR1 hR2
  set Bs := (c * (1 + γ + R)) / (ε * (γ + R)) with hBs
  have hBs0 : 0 ≤ Bs := by rw [hBs]; positivity
  have hM1 : 1 ≤ 4 / ε := by rw [le_div_iff₀ hε0]; linarith
  have hBle : Bs ≤ 4 / ε := by
    rw [hBs, div_le_div_iff₀ (by positivity) hε0]
    have : c * (1 + γ + R) ≤ 4 := by nlinarith
    nlinarith
  have hexp : R / γ ≤ 8 / η := by
    rw [div_le_div_iff₀ hγ0 hη0]; rw [hγ]; nlinarith
  have hT : Bs ^ (R / γ) ≤ (4 / ε) ^ (8 / η) :=
    calc Bs ^ (R / γ) ≤ (4 / ε) ^ (R / γ) :=
          Real.rpow_le_rpow hBs0 hBle (by positivity)
      _ ≤ (4 / ε) ^ (8 / η) := Real.rpow_le_rpow_of_exponent_le hM1 hexp
  set M := 4 / ε with hM
  set T' := M ^ (8 / η) with hT'
  have hT'1 : 1 ≤ T' := Real.one_le_rpow hM1 (by positivity)
  have hεinv : 1 ≤ ε⁻¹ := by
    rw [one_le_inv₀ hε0]; linarith
  have hMeq : M = 4 * ε⁻¹ := by rw [hM]; ring
  -- a ≤ M^(1+8/η)
  have ha : aOf ε γ ≤ M ^ (1 + 8 / η) := by
    have hMT : M ^ (1 + 8 / η) = M * T' := by
      rw [hT', Real.rpow_add (by linarith), Real.rpow_one]
    rw [hMT]
    unfold aOf
    rw [hc, hR]
    apply max_le
    · rw [hMeq]; nlinarith [mul_le_mul hεinv hT'1 (by norm_num) (by linarith : (0:ℝ) ≤ ε⁻¹)]
    · have h2c : 2 / c ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hinner : ε + ε⁻¹ * Bs ^ (R / γ) ≤ 2 * (ε⁻¹ * T') := by
        have : ε⁻¹ * Bs ^ (R / γ) ≤ ε⁻¹ * T' := mul_le_mul_of_nonneg_left hT (by positivity)
        have h3 : 1 ≤ ε⁻¹ * T' := by nlinarith
        linarith
      calc 2 / c * (ε + ε⁻¹ * Bs ^ (R / γ)) ≤ 2 * (2 * (ε⁻¹ * T')) := by
            apply mul_le_mul h2c hinner (by positivity) (by norm_num)
        _ = M * T' := by rw [hMeq]; ring
  have hapos : 0 < aOf ε γ := by have := Common.aOf_ge ε γ; linarith
  have hlogM : Real.log M ≤ 5 * Real.log (1 / η) := by
    have hL2 : 2 ≤ Real.log (1 / η) := by
      rw [Real.le_log_iff_exp_le (by positivity)]
      have := Real.exp_one_lt_d9
      have e2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      rw [le_div_iff₀ hη0]
      nlinarith [Real.exp_pos 1]
    have hlogε : Real.log ε = p * (-Real.log (1 / η) - Real.log 16) := by
      rw [hε, Real.log_rpow (by positivity), Real.log_div hη0.ne' (by norm_num), one_div,
        Real.log_inv]; ring
    have hlogM : Real.log M = Real.log 4 - Real.log ε := by
      rw [hM, Real.log_div (by norm_num) hε0.ne']
    have h2 : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    have h16 : Real.log 16 = 4 * Real.log 2 := by
      rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    rw [hlogM, hlogε, h4, h16]
    nlinarith
  have hlogA : Real.log (aOf ε γ) ≤ (1 + 8 / η) * Real.log M := by
    calc Real.log (aOf ε γ) ≤ Real.log (M ^ (1 + 8 / η)) := Real.log_le_log hapos ha
      _ = (1 + 8 / η) * Real.log M := Real.log_rpow (by linarith) _
  have hLpos : 0 ≤ Real.log (1 / η) := by
    apply Real.log_nonneg; rw [le_div_iff₀ hη0]; linarith
  have hlM0 : 0 ≤ Real.log M := Real.log_nonneg hM1
  have hη1 : 1 ≤ η⁻¹ := by rw [one_le_inv₀ hη0]; linarith
  calc Real.log (aOf ε γ) ≤ (1 + 8 / η) * Real.log M := hlogA
    _ ≤ (9 * η⁻¹) * (5 * Real.log (1 / η)) := by
        apply mul_le_mul _ hlogM hlM0 (by positivity)
        rw [div_eq_mul_inv]; linarith
    _ = 45 * η⁻¹ * Real.log (1 / η) := by ring

theorem chk_eq_20_log_a :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → η ≤ 1 / 10 →
      Real.log (aOf ((η / 16) ^ (pSil + η)) (η / 4)) ≤ C * η⁻¹ * Real.log (1 / η) :=
  ⟨45, by norm_num, bound⟩

end SilverRateLB.Dev.E20
end
theorem solution : type_of% @SilverRateLB.Dev.E20.chk_eq_20_log_a := @SilverRateLB.Dev.E20.chk_eq_20_log_a
