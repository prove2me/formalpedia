-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_social_cost_perturbation_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T14:13:55.567275+00:00
-- url     : https://prove2.me/submissions/df7175fc-792b-4d58-b548-6b5063968f01

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_d9.hex_5a.Thm_CarbonPricingTraffic_lemma_4_1_weighted_lipschitz
import Theorems.hex_ea.hex_d8.Thm_CarbonPricingTraffic_section_7_travel_time_perturbation_bound

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (Lτ : ℝ) (hLτ0 : 0 ≤ Lτ)
    (hLτ : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      Real.sqrt (∑ ip, (τ x ip - τ y ip) ^ 2) ≤ Lτ * Real.sqrt (∑ ip, (x ip - y ip) ^ 2))
    (g0 : J → N.Path → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j) (σ : J → ℝ)
    (ls : J → ℝ) (xstar : N.Flow) (hxstar : xstar ∈ N.WE τ (Inst.constExt g0) ls)
    (l : J → ℝ) (x : N.Flow) (hx : x ∈ N.WE τ (Inst.constExt g0) l) :
    |(∑ ip, τ x ip * x ip + ∑ j, σ j * Inst.totalExt (Inst.constExt g0) j x) -
        (∑ ip, τ xstar ip * xstar ip + ∑ j, σ j * Inst.totalExt (Inst.constExt g0) j xstar)| ≤
      (Lτ * Real.sqrt (∑ ip, xstar ip ^ 2) + Real.sqrt (∑ ip, τ xstar ip ^ 2) +
          ∑ j, |σ j| * Real.sqrt (∑ ip, g0 j ip ^ 2)) *
          (Real.sqrt (∑ j, w j * ∑ ip, g0 j ip ^ 2) / μ) *
          Real.sqrt (∑ j, (l j - ls j) ^ 2 / w j) +
        Lτ * (Real.sqrt (∑ j, w j * ∑ ip, g0 j ip ^ 2) / μ) ^ 2 *
          Real.sqrt (∑ j, (l j - ls j) ^ 2 / w j) ^ 2 := by
  set s := Real.sqrt (∑ j, (l j - ls j) ^ 2 / w j) with hs
  set K := Real.sqrt (∑ j, w j * ∑ ip, g0 j ip ^ 2) / μ with hK
  set G : J → N.Flow → ℝ := fun j y => Inst.totalExt (Inst.constExt g0) j y with hG
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hK0 : 0 ≤ K := by positivity
  have hT := section_7_travel_time_perturbation_bound N τ μ hμ hsm Lτ hLτ0 hLτ g0 w hw ls xstar
    hxstar l x hx
  have hW := (lemma_4_1_weighted_lipschitz N τ μ hμ hsm g0 w hw ls l xstar x hxstar hx).2
  have hdG : ∀ j, |G j x - G j xstar| ≤ Real.sqrt (∑ ip, g0 j ip ^ 2) * K * s := by
    intro j
    have h1 := hW j
    change μ * |G j x - G j xstar| ≤ _ at h1
    rw [hK, mul_div_assoc', div_mul_eq_mul_div, le_div_iff₀ hμ]
    linarith
  have hE : |∑ j, σ j * G j x - ∑ j, σ j * G j xstar| ≤
      (∑ j, |σ j| * Real.sqrt (∑ ip, g0 j ip ^ 2)) * K * s := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [← mul_sub, abs_mul]
    calc |σ j| * |G j x - G j xstar| ≤ |σ j| * (Real.sqrt (∑ ip, g0 j ip ^ 2) * K * s) :=
          mul_le_mul_of_nonneg_left (hdG j) (abs_nonneg _)
      _ = _ := by ring
  have hsplit : (∑ ip, τ x ip * x ip + ∑ j, σ j * G j x) -
      (∑ ip, τ xstar ip * xstar ip + ∑ j, σ j * G j xstar) =
      (∑ ip, τ x ip * x ip - ∑ ip, τ xstar ip * xstar ip) +
        (∑ j, σ j * G j x - ∑ j, σ j * G j xstar) := by ring
  change |(∑ ip, τ x ip * x ip + ∑ j, σ j * G j x) -
      (∑ ip, τ xstar ip * xstar ip + ∑ j, σ j * G j xstar)| ≤ _
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  have := add_le_add hT hE
  linarith
