-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_travel_time_revenue_convergence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:59:10.843646+00:00
-- url     : https://prove2.me/submissions/f230887f-bbe8-4bf5-9042-367f4b24c571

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
      (∀ ip, Filter.Tendsto (fun k => τ (xs (lam k)) ip) Filter.atTop (nhds (τ xb ip))) ∧
      Filter.Tendsto (fun k => ∑ ip, τ (xs (lam k)) ip * xs (lam k) ip) Filter.atTop
        (nhds (∑ ip, τ xb ip * xb ip)) ∧
      Filter.Tendsto (fun k => ∑ j, lam k j * Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (∑ j, lb j * B j)) := by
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
  have hlnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep]; exact le_max_left _ _
  have hfk : ∀ k, xs (lam k) ∈ N.feasible := fun k => (hxs _ (hlnn k)).1
  have hxbf : xb ∈ N.feasible := hxb.1
  have hx : Filter.Tendsto (fun k => xs (lam k)) Filter.atTop (nhds xb) := tendsto_pi_nhds.2 hco
  have hxw : Filter.Tendsto (fun k => xs (lam k)) Filter.atTop (nhdsWithin xb N.feasible) :=
    tendsto_nhdsWithin_iff.2 ⟨hx, Filter.Eventually.of_forall hfk⟩
  have hτx : Filter.Tendsto (fun k => τ (xs (lam k))) Filter.atTop (nhds (τ xb)) :=
    (hτ xb hxbf).tendsto.comp hxw
  have hτc : ∀ ip, Filter.Tendsto (fun k => τ (xs (lam k)) ip) Filter.atTop (nhds (τ xb ip)) :=
    tendsto_pi_nhds.1 hτx
  have hlj : ∀ j, Filter.Tendsto (fun k => lam k j) Filter.atTop (nhds (lb j)) :=
    tendsto_pi_nhds.1 hlam
  have hrev : ∑ j, lb j * Inst.totalExt (Inst.constExt g) j xb = ∑ j, lb j * B j :=
    Finset.sum_congr rfl fun j _ => by have := hcs j; linarith [this]
  refine ⟨lb, xb, hlb, hxb, hxbr, hcs, hlam, hτc,
    tendsto_finsetSum _ fun ip _ => (hτc ip).mul (hco ip), ?_⟩
  rw [← hrev]
  exact tendsto_finsetSum _ fun j _ => (hlj j).mul (hGt j)
