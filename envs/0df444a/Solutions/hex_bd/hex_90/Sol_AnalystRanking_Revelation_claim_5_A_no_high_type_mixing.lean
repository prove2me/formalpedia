-- Prove2me | solution 1 for AnalystRanking.Revelation.claim_5_A_no_high_type_mixing
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T11:59:01.358677+00:00
-- url     : https://prove2.me/submissions/50c31d6a-eecd-405c-8553-830d1ca3aee6

import Mathlib
import Definitions.hex_98.hex_a4.Def_AnalystRanking_Revelation_IsCompEq
import Definitions.hex_d5.hex_2f.Def_AnalystRanking_Revelation_qminCheck
import Definitions.hex_79.hex_16.Def_AnalystRanking_Revelation_phiConvexity

open AnalystRanking.Revelation

-- The gain from reporting high on a low signal, scaled by Pr(l)/(w₀ - w₂).
private lemma gain_pos {γ ρ q b φ : ℝ} (hγ : 0 < γ) (hγ2 : γ < 1) (hρ1 : ρ ≤ 1)
    (hb : b < 1) (hφ : 1 < φ) (hq : qminCheck γ ρ φ < q) :
    0 < q * (1 - γ) * φ - (1 - q) * γ - b * ((1 - ρ) * γ * (1 - γ)) * (φ - 1) := by
  have hc := sub_pos.mpr hγ2
  have hd : 0 < (1 - γ) * φ + γ :=
    add_pos (mul_pos hc (zero_lt_one.trans hφ)) hγ
  have hfull := mul_pos (sub_pos.mpr hq) hd
  unfold qminCheck at hfull
  rw [sub_mul, sub_mul γ, mul_assoc (ρ * γ * (1 - γ)), div_mul_cancel₀ _ hd.ne'] at hfull
  have hdiff : 0 ≤ (1 - b) * ((1 - ρ) * γ * (1 - γ)) * (φ - 1) :=
    mul_nonneg (mul_nonneg (sub_nonneg.mpr hb.le)
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hρ1) hγ.le) hc.le)) (sub_nonneg.mpr hφ.le)
  linear_combination hfull + hdiff

theorem solution (γ ρ q w1 w0 w2 : ℝ) (hγ1 : 1 / 2 < γ) (hγ2 : γ < 1) (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (hq0 : 0 < q) (hq1 : q < 1)
    (hw20 : w2 < w0) (hw01 : w0 < w1) (hφ : 1 < phiConvexity w1 w0 w2)
    (hq : qminCheck γ ρ (phiConvexity w1 w0 w2) < q) :
    ∀ b : ℝ, 0 < b → b < 1 → ¬ IsCompEq w1 w0 w2 q γ ρ (b, 1) := by
  -- The comparison only needs the upper bound on ρ and convexity with w₂ < w₀.
  clear hρ0 hw01
  intro b _ hb heq
  have hγ : 0 < γ := by linarith only [hγ1]
  have hm : 0 < sigProbMarg q γ false := by
    simp [sigProbMarg, prior, sigMarg]
    exact add_pos (mul_pos hq0 (sub_pos.mpr hγ2)) (mul_pos (sub_pos.mpr hq1) hγ)
  have hB := sub_pos.mpr hw20
  have hg := mul_pos (gain_pos hγ hγ2 hρ1 hb hφ hq) hB
  unfold phiConvexity at hg
  rw [sub_mul, sub_mul, mul_assoc (q * (1 - γ)), div_mul_cancel₀ _ hB.ne',
    mul_assoc (b * _), sub_mul _ 1, div_mul_cancel₀ _ hB.ne', one_mul] at hg
  -- The low type can deviate to a sure high forecast.
  have hl := heq.2.2.2.2.2.2 0 le_rfl zero_le_one
  simp at hl
  unfold interimPay at hl
  rw [div_le_div_iff_of_pos_right hm] at hl
  apply not_lt_of_ge hl
  simp [prior, sigProb, sigMarg, fprob, rankPay]
  linear_combination hg
