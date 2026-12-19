-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_social_cost_linear_rate
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:20:02.531256+00:00
-- url     : https://prove2.me/submissions/e5608898-7be0-4bc2-9320-c86d48ba4e89

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_5a.hex_8a.Thm_CarbonPricingTraffic_section_7_social_cost_perturbation_bound
import Theorems.hex_9f.hex_8a.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_linear_rate

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Lτ : ℝ) (hLτ0 : 0 ≤ Lτ)
    (hLτ : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      Real.sqrt (∑ ip, (τ x ip - τ y ip) ^ 2) ≤ Lτ * Real.sqrt (∑ ip, (x ip - y ip) ^ 2))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j) (σ : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∀ n, |(∑ ip, τ (xs (lam n)) ip * xs (lam n) ip +
          ∑ j, σ j * Inst.totalExt (Inst.constExt g) j (xs (lam n))) -
        (∑ ip, τ xstar ip * xstar ip + ∑ j, σ j * Inst.totalExt (Inst.constExt g) j xstar)| ≤
      (Lτ * Real.sqrt (∑ ip, xstar ip ^ 2) + Real.sqrt (∑ ip, τ xstar ip ^ 2) +
          ∑ j, |σ j| * Real.sqrt (∑ ip, g j ip ^ 2)) *
          (Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) / μ) *
          Real.sqrt ((1 - α * κ) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 / w j) +
        Lτ * (Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) / μ) ^ 2 *
          ((1 - α * κ) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 / w j) := by
  intro n
  have hnn : ∀ j, 0 ≤ lam n j := by
    cases n with
    | zero => exact h0
    | succ k =>
      intro j; rw [hstep k j]
      exact le_min ((hlo j).trans ((hlsb j).1.trans (hlsb j).2))
        ((hlo j).trans (le_max_left _ _))
  have hrate := section_7_price_corridor_separate_steps_linear_rate N τ μ hμ hsm
    g B w hw xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ α hα hακ hαC lam h0 hstep n
  have hb := section_7_social_cost_perturbation_bound N τ μ hμ hsm Lτ hLτ0 hLτ g w hw σ ls xstar hxstar
    (lam n) (xs (lam n)) (hxs _ hnn)
  set D := ∑ j, (lam n j - ls j) ^ 2 / w j with hD
  set A := (Lτ * Real.sqrt (∑ ip, xstar ip ^ 2) + Real.sqrt (∑ ip, τ xstar ip ^ 2) +
          ∑ j, |σ j| * Real.sqrt (∑ ip, g j ip ^ 2)) *
          (Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) / μ) with hA
  set C := Lτ * (Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) / μ) ^ 2 with hC
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw j).le
  have hA0 : 0 ≤ A := by positivity
  have hC0 : 0 ≤ C := by positivity
  have h1 : Real.sqrt D ≤ Real.sqrt ((1 - α * κ) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 / w j) :=
    Real.sqrt_le_sqrt hrate
  have h2 : Real.sqrt D ^ 2 ≤ (1 - α * κ) ^ n * ∑ j, (lam 0 j - ls j) ^ 2 / w j := by
    rw [Real.sq_sqrt hD0]; exact hrate
  calc _ ≤ A * Real.sqrt D + C * Real.sqrt D ^ 2 := hb
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left h1 hA0) (mul_le_mul_of_nonneg_left h2 hC0)
