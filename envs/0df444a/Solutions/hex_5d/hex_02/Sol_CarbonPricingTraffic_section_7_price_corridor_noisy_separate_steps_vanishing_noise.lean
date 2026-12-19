-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_noisy_separate_steps_vanishing_noise
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T11:24:34.406927+00:00
-- url     : https://prove2.me/submissions/ae83861d-b29a-4a58-a5c5-44ce7671e080

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_d5.hex_cb.Thm_CarbonPricingTraffic_section_7_price_corridor_noisy_separate_steps_eventual_neighbourhood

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
    (κ : ℝ)
    (hκ : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) →
      ∑ j, (l j - ls j) * (Inst.totalExt (Inst.constExt g) j (xs l) -
        Inst.totalExt (Inst.constExt g) j xstar) ≤ -(κ * ∑ j, (l j - ls j) ^ 2 / w j))
    (α : ℝ) (hα : 0 < α) (hκ0 : 0 < κ) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (obs : ℕ → J → ℝ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j) (lam k j + α * w j * (obs k j - B j))))
    (hnoise : Filter.Tendsto (fun k =>
      Real.sqrt (∑ j, w j * (obs k j - Inst.totalExt (Inst.constExt g) j (xs (lam k))) ^ 2))
      Filter.atTop (nhds 0)) :
    Filter.Tendsto (fun n => Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j)) Filter.atTop (nhds 0) ∧
      Filter.Tendsto lam Filter.atTop (nhds ls) := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k =>
      rw [hstep k j]
      exact le_min ((hlo j).trans ((hlsb j).1.trans (hlsb j).2)) ((hlo j).trans (le_max_left _ _))
  have hq1 : Real.sqrt (1 - α * κ) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    nlinarith [mul_pos hα hκ0]
  have hq : 0 < 1 - Real.sqrt (1 - α * κ) := by linarith
  have hd : Filter.Tendsto (fun n => Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j))
      Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro δ hδ
    set q := Real.sqrt (1 - α * κ) with hqdef
    have hVpos : 0 < δ * (1 - q) / (4 * α) := by positivity
    obtain ⟨K, hK⟩ := Filter.eventually_atTop.mp (hnoise.eventually (gt_mem_nhds hVpos))
    have key :=
      section_7_price_corridor_noisy_separate_steps_eventual_neighbourhood N τ μ hμ
        hsm g B w hw xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ α hα hκ0 hακ hαC
        (fun i => lam (i + K)) (fun j => hnn (0 + K) j) (fun i => obs (i + K))
        (fun i j => by
          show lam (i + 1 + K) j = _
          rw [show i + 1 + K = (i + K) + 1 by omega]
          exact hstep _ _)
        (δ * (1 - q) / (4 * α)) (fun i => (hK (i + K) (by omega)).le)
        (δ / 4) (by positivity)
    obtain ⟨N0, hN0⟩ := key
    refine ⟨N0 + K, fun n hn => ?_⟩
    have h1 := hN0 (n - K) (by omega)
    rw [show n - K + K = n by omega] at h1
    have h2 : α * (δ * (1 - q) / (4 * α)) / (1 - q) = δ / 4 := by
      field_simp
    rw [h2] at h1
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (Real.sqrt_nonneg _)]
    linarith
  refine ⟨hd, ?_⟩
  have hsq0 : ∀ a : ℕ → ℝ, Filter.Tendsto (fun k => a k ^ 2) Filter.atTop (nhds 0) →
      Filter.Tendsto a Filter.atTop (nhds 0) := by
    intro a h1
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h2
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using h2
  have hd2 : Filter.Tendsto (fun n => ∑ j, (lam n j - ls j) ^ 2 / w j) Filter.atTop (nhds 0) := by
    have := hd.pow 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at this
    refine this.congr fun n => ?_
    rw [Real.sq_sqrt (Finset.sum_nonneg fun j _ => div_nonneg (sq_nonneg _) (hw j).le)]
  rw [tendsto_pi_nhds]
  intro j
  have h1 : Filter.Tendsto (fun n => (lam n j - ls j) ^ 2 / w j) Filter.atTop (nhds 0) :=
    squeeze_zero (fun n => div_nonneg (sq_nonneg _) (hw j).le)
      (fun n => Finset.single_le_sum (f := fun i => (lam n i - ls i) ^ 2 / w i)
        (fun i _ => div_nonneg (sq_nonneg _) (hw i).le) (Finset.mem_univ j)) hd2
  have h2 : Filter.Tendsto (fun n => (lam n j - ls j) ^ 2) Filter.atTop (nhds 0) := by
    have := h1.const_mul (w j)
    rw [mul_zero] at this
    refine this.congr fun n => ?_
    field_simp [(hw j).ne']
  have h3 := hsq0 _ h2
  rw [tendsto_zero_iff_norm_tendsto_zero] at h3
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact h3
