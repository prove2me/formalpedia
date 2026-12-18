-- Prove2me | solution 1 for CarbonPricingTraffic.corollary_4_3_factor_asymptotics
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T04:13:57.121504+00:00
-- url     : https://prove2.me/submissions/9cf6147b-2594-462d-af6d-8a348957dce4

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Definitions.hex_36.hex_c6.Def_CarbonPricingTraffic_Potentials
import Theorems.hex_28.hex_db.Thm_CarbonPricingTraffic_corollary_4_3_factor_sublinear

open CarbonPricingTraffic in
theorem solution :
    (∀ d : ℝ, 0 < d → d / (1 + Real.log (d + 1)) ≤ 1 / (1 - betaFn d) ∧
        1 / (1 - betaFn d) ≤ 1 + d / Real.log (d + 1)) ∧
      Filter.Tendsto (fun d : ℝ => 1 / (1 - betaFn d) * Real.log (d + 1) / d) Filter.atTop (nhds 1) := by
  have hsub := corollary_4_3_factor_sublinear
  have lower : ∀ d : ℝ, 0 < d → 0 < 1 - betaFn d ∧
      d / (1 + Real.log (d + 1)) ≤ 1 / (1 - betaFn d) := by
    intro d hd
    have hd0 : d ≠ 0 := hd.ne'
    have hpos : (0 : ℝ) < d + 1 := by linarith
    have hL : 0 < Real.log (d + 1) := Real.log_pos (by linarith)
    set u := Real.log (d + 1) / d with hu
    have hu0 : 0 < u := div_pos hL hd
    have hexp : (d + 1) / d = 1 + 1 / d := by field_simp
    have hpow : (d + 1) ^ ((d + 1) / d) = (d + 1) * Real.exp u := by
      rw [hexp, Real.rpow_add hpos, Real.rpow_one, Real.rpow_def_of_pos hpos, hu]
      congr 2; ring
    have hβ : betaFn d = d / ((d + 1) * Real.exp u) := by
      unfold betaFn; rw [if_neg hd0, hpow]
    have hE : 0 < Real.exp u := Real.exp_pos u
    -- `e^{-u} ≥ 1 - u`
    have hinv : 1 - u ≤ (Real.exp u)⁻¹ := by
      rw [← Real.exp_neg]; linarith [Real.add_one_le_exp (-u)]
    -- `1 - β ≤ 1/(d+1) + u`
    have hgap : 1 - betaFn d ≤ 1 / (d + 1) + u := by
      have e : betaFn d = d / (d + 1) * (Real.exp u)⁻¹ := by
        rw [hβ]; field_simp
      rw [e]
      have h1 : d / (d + 1) * (1 - u) ≤ d / (d + 1) * (Real.exp u)⁻¹ :=
        mul_le_mul_of_nonneg_left hinv (by positivity)
      have h2 : d / (d + 1) * u ≤ u := by
        have : d / (d + 1) ≤ 1 := by rw [div_le_one hpos]; linarith
        nlinarith
      have h3 : 1 - d / (d + 1) = 1 / (d + 1) := by field_simp; ring
      nlinarith
    have hgap' : 1 / (d + 1) + u ≤ (1 + Real.log (d + 1)) / d := by
      rw [hu, add_div]
      have : 1 / (d + 1) ≤ 1 / d := one_div_le_one_div_of_le hd (by linarith)
      linarith
    have hpos' : 0 < 1 - betaFn d := ((hsub.1 d hd) |> fun _ => by
      have hb : betaFn d < 1 := by
        have hle : betaFn d ≤ d / (d + 1) := by
          rw [hβ, div_le_div_iff₀ (by positivity) hpos]
          have : 1 ≤ Real.exp u := by linarith [Real.add_one_le_exp u]
          nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hd.le hpos.le)]
        have : d / (d + 1) < 1 := by rw [div_lt_one hpos]; linarith
        linarith
      linarith)
    refine ⟨hpos', ?_⟩
    calc d / (1 + Real.log (d + 1)) = 1 / ((1 + Real.log (d + 1)) / d) := by
          field_simp
      _ ≤ 1 / (1 - betaFn d) := one_div_le_one_div_of_le hpos' (hgap.trans hgap')
  refine ⟨fun d hd => ⟨(lower d hd).2, hsub.1 d hd⟩, ?_⟩
  have hlog : Filter.Tendsto (fun d : ℝ => Real.log (d + 1)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Filter.tendsto_atTop_add_const_right _ 1 Filter.tendsto_id)
  -- lower envelope `log(d+1)/(1+log(d+1)) = 1 - 1/(1+log(d+1)) → 1`
  have hlo : Filter.Tendsto (fun d : ℝ => 1 - (1 + Real.log (d + 1))⁻¹) Filter.atTop (nhds 1) := by
    have : Filter.Tendsto (fun d : ℝ => 1 + Real.log (d + 1)) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_left _ 1 hlog
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub this.inv_tendsto_atTop
  -- upper envelope `log(d+1)/d + 1 → 1`
  have hup : Filter.Tendsto (fun d : ℝ => Real.log (d + 1) / d + 1) Filter.atTop (nhds 1) := by
    have h1 : Filter.Tendsto (fun d : ℝ => Real.log (d + 1) / (d + 1)) Filter.atTop (nhds 0) := by
      have := Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
      have h := this.comp (Filter.tendsto_atTop_add_const_right _ 1 Filter.tendsto_id)
      simp only [pow_one, one_mul, add_zero] at h
      exact h
    have h2 : Filter.Tendsto (fun d : ℝ => (d + 1) / d) Filter.atTop (nhds 1) := by
      have : Filter.Tendsto (fun d : ℝ => 1 + d⁻¹) Filter.atTop (nhds 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).add tendsto_inv_atTop_zero
      refine this.congr' ?_
      filter_upwards [Filter.eventually_gt_atTop 0] with d hd
      field_simp
    have h3 := (h1.mul h2).add_const 1
    simp only [zero_mul, zero_add] at h3
    refine h3.congr' ?_
    filter_upwards [Filter.eventually_gt_atTop 0] with d hd
    have : d + 1 ≠ 0 := by linarith
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hup ?_ ?_
  · filter_upwards [Filter.eventually_gt_atTop 0] with d hd
    obtain ⟨-, hl⟩ := lower d hd
    have hL : 0 < Real.log (d + 1) := Real.log_pos (by linarith)
    have e : 1 - (1 + Real.log (d + 1))⁻¹ = d / (1 + Real.log (d + 1)) * Real.log (d + 1) / d := by
      field_simp; ring
    rw [e]
    gcongr
  · filter_upwards [Filter.eventually_gt_atTop 0] with d hd
    have hu := hsub.1 d hd
    have hL : 0 < Real.log (d + 1) := Real.log_pos (by linarith)
    calc 1 / (1 - betaFn d) * Real.log (d + 1) / d
        ≤ (1 + d / Real.log (d + 1)) * Real.log (d + 1) / d := by gcongr
      _ = Real.log (d + 1) / d + 1 := by field_simp
