-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_emission_convergence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:56:08.609391+00:00
-- url     : https://prove2.me/submissions/72aa9d8d-acc9-44e6-9f51-6fcc5f0408e1

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_97.hex_8e.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_price_convergence

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (hfeas : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g) B y)
    (α : J → ℝ) (hα : ∀ j, 0 < α j) (hαC : ∑ j, α j * ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, 0 ≤ lb j) ∧ xb ∈ N.WE τ (Inst.constExt g) lb ∧
      N.Respects (Inst.constExt g) B xb ∧
      (∀ j, lb j * (Inst.totalExt (Inst.constExt g) j xb - B j) = 0) ∧
      Filter.Tendsto lam Filter.atTop (nhds lb) ∧
      (∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xb))) ∧
      (∀ j, 0 < lb j → Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (B j))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop, ∀ j,
        Inst.totalExt (Inst.constExt g) j (xs (lam k)) ≤ B j + ε := by
  obtain ⟨lb, xb, hlb, hxb, hxbr, hcs, hlam, hflow⟩ :=
    section_7_multi_pollutant_trial_and_error_separate_steps_price_convergence N τ hτ μ hμ hsm g B
      hfeas α hα hαC xs hxs lam h0 hstep
  have hsq0 : ∀ a : ℕ → ℝ, Filter.Tendsto (fun k => a k ^ 2) Filter.atTop (nhds 0) →
      Filter.Tendsto a Filter.atTop (nhds 0) := by
    intro a h1
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h2
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using h2
  have hco : ∀ ip, Filter.Tendsto (fun k => xs (lam k) ip) Filter.atTop (nhds (xb ip)) := by
    intro ip
    have h1 : Filter.Tendsto (fun k => (xs (lam k) ip - xb ip) ^ 2) Filter.atTop (nhds 0) :=
      squeeze_zero (fun k => sq_nonneg _)
        (fun k => Finset.single_le_sum (f := fun i => (xs (lam k) i - xb i) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ ip)) hflow
    have h3 := hsq0 _ h1
    rw [tendsto_zero_iff_norm_tendsto_zero] at h3
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact h3
  have hGt : ∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
      Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xb)) := by
    intro j
    simp only [Inst.totalExt, Inst.constExt]
    exact tendsto_finsetSum _ fun ip _ => (hco ip).const_mul _
  refine ⟨lb, xb, hlb, hxb, hxbr, hcs, hlam, hGt, fun j hj => ?_, fun ε hε => ?_⟩
  · have heq : Inst.totalExt (Inst.constExt g) j xb = B j := by
      have h := hcs j
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h hj.ne'
      · linarith
    rw [← heq]; exact hGt j
  · refine Filter.eventually_all.2 fun j => ?_
    have hlt : Inst.totalExt (Inst.constExt g) j xb < B j + ε := by
      have := hxbr j; linarith
    exact ((hGt j).eventually (gt_mem_nhds hlt)).mono fun k hk => hk.le
