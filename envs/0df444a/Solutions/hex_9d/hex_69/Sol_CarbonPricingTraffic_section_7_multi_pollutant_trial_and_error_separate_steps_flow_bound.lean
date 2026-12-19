-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_flow_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:56:02.777295+00:00
-- url     : https://prove2.me/submissions/c9f9312e-f763-4426-a079-6998cb3e6226

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_d9.hex_5a.Thm_CarbonPricingTraffic_lemma_4_1_weighted_lipschitz
import Theorems.hex_22.hex_68.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_linear_rate

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n, Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2) ≤
      Real.sqrt (∑ i, w i * ∑ ip, g i ip ^ 2) / μ *
        Real.sqrt ((1 - α * κ) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 / w j) := by
  intro n
  have hnn : ∀ j, 0 ≤ lam n j := by
    cases n with
    | zero => exact h0
    | succ k => intro j; rw [hstep k j]; exact le_max_left _ _
  have hrate := section_7_multi_pollutant_trial_and_error_separate_steps_linear_rate N τ μ hμ hsm
    g B w hw xs hxs ls hls xstar hxstar hB hcs κ hκ α hα hακ hαC lam h0 hstep n
  have hL := (lemma_4_1_weighted_lipschitz N τ μ hμ hsm g w hw ls (lam n) xstar (xs (lam n))
    hxstar (hxs _ hnn)).1
  have h1 : Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) ≤
      Real.sqrt ((1 - α * κ) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 / w j) := Real.sqrt_le_sqrt hrate
  have h2 : μ * Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2) ≤
      Real.sqrt (∑ i, w i * ∑ ip, g i ip ^ 2) *
        Real.sqrt ((1 - α * κ) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 / w j) :=
    hL.trans (mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _))
  rw [div_mul_eq_mul_div, le_div_iff₀ hμ]; linarith
