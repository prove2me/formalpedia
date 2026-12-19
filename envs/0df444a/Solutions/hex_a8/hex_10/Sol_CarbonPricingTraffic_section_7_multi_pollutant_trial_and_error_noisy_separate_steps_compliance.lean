-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_noisy_separate_steps_compliance
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T10:50:59.487576+00:00
-- url     : https://prove2.me/submissions/bc7d189d-2b00-4e9f-a7cc-502cc205c135

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_c0.hex_a1.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_noisy_separate_steps_price_convergence

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (hfeas : ∃ y ∈ N.feasible, N.Respects (Inst.constExt g) B y)
    (α : ℝ) (hα : 0 < α) (hαC : α * ∑ j, w j * ∑ ip, g j ip ^ 2 < 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = max 0 (lam k j + α * w j * (obs k j - B j)))
    (hnoise : Summable fun k =>
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) :
    ∃ lb : J → ℝ, ∃ xb : N.Flow, (∀ j, 0 ≤ lb j) ∧ xb ∈ N.WE τ (Inst.constExt g) lb ∧
      N.Respects (Inst.constExt g) B xb ∧
      (∀ j, lb j * (Inst.totalExt (Inst.constExt g) j xb - B j) = 0) ∧
      (∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xb))) ∧
      (∀ j, Filter.Tendsto (fun k => obs k j) Filter.atTop
        (nhds (Inst.totalExt (Inst.constExt g) j xb))) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ k in Filter.atTop, ∀ j,
        Inst.totalExt (Inst.constExt g) j (xs (lam k)) ≤ B j + ε ∧ obs k j ≤ B j + ε := by
  obtain ⟨lb, xb, hlb, hxb, hxbr, hcs, -, hflow⟩ :=
    section_7_multi_pollutant_trial_and_error_noisy_separate_steps_price_convergence N τ hτ μ hμ hsm
      g B w hw hfeas α hα hαC xs hxs lam h0 obs hstep hnoise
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
  have hν := hnoise.tendsto_atTop_zero
  have hν2 : Filter.Tendsto (fun k =>
      (Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) ^ 2)
      Filter.atTop (nhds 0) := by
    simpa using hν.pow 2
  have hobs : ∀ j, Filter.Tendsto (fun k => obs k j) Filter.atTop
      (nhds (Inst.totalExt (Inst.constExt g) j xb)) := by
    intro j
    have hd : Filter.Tendsto (fun k => obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k)))
        Filter.atTop (nhds 0) := by
      refine hsq0 _ ?_
      have hb := hν2.div_const (w j)
      rw [zero_div] at hb
      refine squeeze_zero (fun k => sq_nonneg _) (fun k => ?_) hb
      rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)),
        le_div_iff₀ (hw j), mul_comm]
      exact Finset.single_le_sum
        (f := fun i => w i * (obs k i - Inst.totalExt (Inst.constExt g) i (xs (lam k))) ^ 2)
        (fun i _ => mul_nonneg (hw i).le (sq_nonneg _)) (Finset.mem_univ j)
    have := hd.add (hGt j)
    simpa only [sub_add_cancel, zero_add] using this
  refine ⟨lb, xb, hlb, hxb, hxbr, hcs, hGt, hobs, fun ε hε => ?_⟩
  refine Filter.eventually_all.2 fun j => ?_
  have hlt : Inst.totalExt (Inst.constExt g) j xb < B j + ε := by
    have := hxbr j; linarith
  exact (((hGt j).eventually (gt_mem_nhds hlt)).and ((hobs j).eventually (gt_mem_nhds hlt))).mono
    fun k hk => ⟨hk.1.le, hk.2.le⟩
