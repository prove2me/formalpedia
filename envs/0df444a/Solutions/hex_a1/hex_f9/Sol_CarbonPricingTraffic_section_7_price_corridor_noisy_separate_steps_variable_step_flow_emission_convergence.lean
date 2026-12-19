-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_variable_step_flow_emission_convergence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:39:54.868455+00:00
-- url     : https://prove2.me/submissions/05e09c2b-8721-49a6-925b-7fe0e0cf8c4f

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_92.hex_80.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_variable_step_vanishing_noise
import Theorems.hex_79.hex_bc.Thm_CarbonPricingTraffic_section_7_flow_emission_convergence_of_price_convergence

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
    (η : ℕ → ℝ) (hη : ∀ k, 0 < η k) (hηκ : ∀ k, η k * κ ≤ 1)
    (hηC : ∀ k, η k * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + η k * w j * (obs k j - B j))))
    (hdiv : Filter.Tendsto (fun n => ∑ k ∈ Finset.range n, η k) Filter.atTop Filter.atTop)
    (hnoise : Filter.Tendsto (fun k => Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun k => xs (lam k)) Filter.atTop (nhds xstar) ∧
    (∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k))) Filter.atTop
      (nhds (Inst.totalExt (Inst.constExt g) j xstar))) ∧
    (∀ j, Filter.Tendsto (fun k => obs k j) Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xstar))) ∧
    (∀ ε > 0, ∀ᶠ k in Filter.atTop, ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j (xs (lam k)) ≤ B j + ε) ∧
    (∀ ε > 0, ∀ᶠ k in Filter.atTop, ∀ j, lo j < ls j → B j - ε ≤ Inst.totalExt (Inst.constExt g) j (xs (lam k))) := by
  have hl := (section_7_price_corridor_noisy_separate_steps_variable_step_vanishing_noise N τ μ hμ hsm g B w hw xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ0 hκ η hη hηκ hηC lam h0 obs hstep hdiv hnoise).2
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k =>
      rw [hstep k j]
      exact le_min ((hlo j).trans ((hlsb j).1.trans (hlsb j).2)) ((hlo j).trans (le_max_left _ _))
  have hbr := section_7_flow_emission_convergence_of_price_convergence N τ μ hμ hsm g ls xstar hxstar lam (fun k => xs (lam k))
    (fun k => hxs (lam k) (hnn k)) hl
  have hobs : ∀ j, Filter.Tendsto (fun k => obs k j) Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xstar)) := by
    intro j
    have he2 : Filter.Tendsto (fun k => (Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)) ^ 2 / w j) Filter.atTop (nhds 0) := by
      have := (hnoise.pow 2).div_const (w j)
      simpa using this
    have hd2 : Filter.Tendsto (fun k => (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2)
        Filter.atTop (nhds 0) := by
      refine squeeze_zero (fun k => sq_nonneg _) (fun k => ?_) he2
      rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => mul_nonneg (hw i).le (sq_nonneg _)),
        le_div_iff₀ (hw j), mul_comm]
      exact Finset.single_le_sum (f := fun i => w i * (obs k i - Inst.totalExt (Inst.constExt g) i (xs (lam k))) ^ 2)
        (fun i _ => mul_nonneg (hw i).le (sq_nonneg _)) (Finset.mem_univ j)
    have hd : Filter.Tendsto (fun k => obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) Filter.atTop (nhds 0) := by
      have h2 := (Real.continuous_sqrt.tendsto 0).comp hd2
      simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h2
      rw [tendsto_zero_iff_norm_tendsto_zero]
      simpa only [Real.norm_eq_abs] using h2
    have := hd.add (hbr.2.2 j)
    simpa using this
  refine ⟨hbr.2.1, hbr.2.2, hobs, fun ε hε => ?_, fun ε hε => ?_⟩
  · rw [Filter.eventually_all]
    intro j
    filter_upwards [(hbr.2.2 j).eventually (gt_mem_nhds (show (Inst.totalExt (Inst.constExt g) j xstar) < Inst.totalExt (Inst.constExt g) j xstar + ε by linarith))] with k hk
    intro hj
    linarith [hdown j hj]
  · rw [Filter.eventually_all]
    intro j
    filter_upwards [(hbr.2.2 j).eventually (lt_mem_nhds (show Inst.totalExt (Inst.constExt g) j xstar - ε < (Inst.totalExt (Inst.constExt g) j xstar) by linarith))] with k hk
    intro hj
    linarith [hup j hj]
