-- Prove2me | solution 1 for AnalystRanking.Revelation.claim_6_A_i_sigmaLCheck_convexity
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:34:22.673568+00:00
-- url     : https://prove2.me/submissions/70503437-7211-4976-af22-5691d18ef397

import Mathlib
import Definitions.hex_6d.hex_b5.Def_AnalystRanking_Revelation_sigmaLCheck

open AnalystRanking.Revelation

theorem solution (γ ρ q φ : ℝ) (hγ1 : 1 / 2 < γ) (hγ2 : γ < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hφ : 1 < φ) :
    (q < γ → deriv (fun φ' => sigmaLCheck γ ρ φ' q) φ < 0) ∧
      (γ ≤ q → 0 ≤ deriv (fun φ' => sigmaLCheck γ ρ φ' q) φ) := by
  let χ := ρ * γ * (1 - γ)
  let D := (q * (1 - γ) ^ 2 + (1 - q) * γ ^ 2) + χ
  have hD : 0 < D := by
    have hγ : 0 < γ := by linarith
    have hγ' := sub_pos.mpr hγ2
    have hq' := sub_pos.mpr hq1
    unfold D χ
    positivity
  have ht := sub_pos.mpr hφ
  have hx := hasDerivAt_id' φ
  have hr := ((hx.const_mul (1 - γ)).add_const γ).fun_div (hx.sub_const 1) ht.ne'
  have hs : HasDerivAt (fun x => sigmaLCheck γ ρ x q) ((q - γ) / (φ - 1) ^ 2 / D) φ := by
    convert! (((hr.mul_const (q - γ)).add_const χ).div_const D).const_sub 1 using 1
    ring
  rw [hs.deriv]
  have ht2 := pow_pos ht 2
  constructor
  · intro h
    exact div_neg_of_neg_of_pos (div_neg_of_neg_of_pos (sub_neg.mpr h) ht2) hD
  · intro h
    exact div_nonneg (div_nonneg (sub_nonneg.mpr h) ht2.le) hD.le
