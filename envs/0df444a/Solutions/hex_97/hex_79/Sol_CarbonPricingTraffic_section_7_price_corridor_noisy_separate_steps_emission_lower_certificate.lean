-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_emission_lower_certificate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:28:13.947285+00:00
-- url     : https://prove2.me/submissions/b24b273f-85cf-4ba8-9ec3-f6d0dbab48f3

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_87.hex_99.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_linear_rate
import Theorems.hex_d9.hex_5a.Thm_CarbonPricingTraffic_lemma_4_1_weighted_lipschitz

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ) (hκ0 : 0 < κ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α * w j * (obs k j - B j))))
    (V : ℝ) (hV : ∀ k,
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2) ≤ V)
    (R0 : ℝ) (hR0 : Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) ≤ R0) :
    ∀ n j, lo j < ls j → B j - Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ i, w i * ∑ ip, g i ip ^ 2) / μ * (Real.sqrt (1 - α * κ) ^ n * R0 + α * V / (1 - Real.sqrt (1 - α * κ))) ≤
      Inst.totalExt (Inst.constExt g) j (xs (lam n)) := by
  intro n j hj
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k =>
      rw [hstep k j]
      exact le_min ((hlo j).trans ((hlsb j).1.trans (hlsb j).2)) ((hlo j).trans (le_max_left _ _))
  have hlr := section_7_price_corridor_noisy_separate_steps_linear_rate N τ μ hμ hsm g B w hw xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ α hα hακ hαC lam h0 obs hstep V hV n
  set q := Real.sqrt (1 - α * κ) with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hq1 : q < 1 := by
    rw [hq, Real.sqrt_lt' one_pos]
    nlinarith [mul_pos hα hκ0]
  have hV0 : 0 ≤ V := (Real.sqrt_nonneg _).trans (hV 0)
  have hgeo : ∑ i ∈ Finset.range n, q ^ i ≤ 1 / (1 - q) := by
    rw [geom_sum_eq hq1.ne, le_div_iff₀ (by linarith)]
    have : 0 ≤ q ^ n := pow_nonneg hq0 n
    have e : (q ^ n - 1) / (q - 1) * (1 - q) = 1 - q ^ n := by
      have hne : q - 1 ≠ 0 := (show q - 1 < 0 by linarith).ne
      rw [div_mul_eq_mul_div, div_eq_iff hne]
      ring
    rw [e]
    linarith
  have hs : Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤ q ^ n * R0 + α * V / (1 - q) := by
    have h1 : q ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j) ≤ q ^ n * R0 :=
      mul_le_mul_of_nonneg_left hR0 (pow_nonneg hq0 n)
    have h2 : α * V * ∑ i ∈ Finset.range n, q ^ i ≤ α * V * (1 / (1 - q)) :=
      mul_le_mul_of_nonneg_left hgeo (mul_nonneg hα.le hV0)
    have h3 : α * V * (1 / (1 - q)) = α * V / (1 - q) := by ring
    linarith
  have hW := (lemma_4_1_weighted_lipschitz N τ μ hμ hsm g w hw ls (lam n) xstar (xs (lam n)) hxstar
    (hxs (lam n) (hnn n))).2 j
  have hL0 : 0 ≤ Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ i, w i * ∑ ip, g i ip ^ 2) / μ := by
    positivity
  have h4 : Inst.totalExt (Inst.constExt g) j xstar - Inst.totalExt (Inst.constExt g) j (xs (lam n)) ≤
      Real.sqrt (∑ ip, g j ip ^ 2) * Real.sqrt (∑ i, w i * ∑ ip, g i ip ^ 2) / μ *
        Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]
    have := mul_le_mul_of_nonneg_left (neg_abs_le (Inst.totalExt (Inst.constExt g) j (xs (lam n)) - Inst.totalExt (Inst.constExt g) j xstar)) hμ.le
    linarith
  have h5 := mul_le_mul_of_nonneg_left hs hL0
  have h6 : B j ≤ Inst.totalExt (Inst.constExt g) j xstar := hup j hj
  linarith
