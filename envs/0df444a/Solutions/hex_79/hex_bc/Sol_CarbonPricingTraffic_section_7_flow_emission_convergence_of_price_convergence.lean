-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_flow_emission_convergence_of_price_convergence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:36:28.066208+00:00
-- url     : https://prove2.me/submissions/a48243d9-0fb4-4bbd-8176-6c92c8d30af2

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : J → N.Path → ℝ) (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g0) ls)
    (lam : ℕ → J → ℝ) (x : ℕ → N.Flow) (hx : ∀ k, x k ∈ N.WE τ (Inst.constExt g0) (lam k))
    (hlam : Filter.Tendsto lam Filter.atTop (nhds ls)) :
    (∀ k, μ ^ 2 * ∑ ip, (x k ip - xstar ip) ^ 2 ≤
      ∑ ip, (∑ j, (lam k j - ls j) * g0 j ip) ^ 2) ∧
    Filter.Tendsto x Filter.atTop (nhds xstar) ∧
    ∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g0) j (x k)) Filter.atTop
      (nhds (Inst.totalExt (Inst.constExt g0) j xstar)) := by
  have hbd : ∀ k, μ ^ 2 * ∑ ip, (x k ip - xstar ip) ^ 2 ≤
      ∑ ip, (∑ j, (lam k j - ls j) * g0 j ip) ^ 2 := fun k =>
    (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g0 ls (lam k) xstar (x k) hxstar (hx k)).2
  have hF : Filter.Tendsto (fun k => ∑ ip, (∑ j, (lam k j - ls j) * g0 j ip) ^ 2)
      Filter.atTop (nhds 0) := by
    have hc : Continuous (fun l : J → ℝ => ∑ ip, (∑ j, (l j - ls j) * g0 j ip) ^ 2) := by
      fun_prop
    have h := (hc.tendsto ls).comp hlam
    simpa [Function.comp_def] using h
  have hμ2 : 0 < μ ^ 2 := by positivity
  have hS : Filter.Tendsto (fun k => ∑ ip, (x k ip - xstar ip) ^ 2) Filter.atTop (nhds 0) := by
    have h := hF.div_const (μ ^ 2)
    rw [zero_div] at h
    refine squeeze_zero (fun k => Finset.sum_nonneg fun ip _ => sq_nonneg _) (fun k => ?_) h
    rw [le_div_iff₀ hμ2, mul_comm]
    exact hbd k
  have hxlim : Filter.Tendsto x Filter.atTop (nhds xstar) := by
    rw [tendsto_pi_nhds]
    intro ip
    have h1 : Filter.Tendsto (fun k => (x k ip - xstar ip) ^ 2) Filter.atTop (nhds 0) :=
      squeeze_zero (fun k => sq_nonneg _)
        (fun k => Finset.single_le_sum (f := fun i => (x k i - xstar i) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ ip)) hS
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h2
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [Real.norm_eq_abs] using h2
  refine ⟨hbd, hxlim, fun j => ?_⟩
  have hc : Continuous (fun y : N.Flow => Inst.totalExt (Inst.constExt g0) j y) := by
    unfold Inst.totalExt Inst.constExt
    fun_prop
  exact (hc.tendsto xstar).comp hxlim
