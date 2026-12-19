-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_separate_steps_delayed_flow_emission_convergence
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:06:42.506578+00:00
-- url     : https://prove2.me/submissions/2e98a964-4432-4790-806b-f2610745f6ae

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_7c.hex_49.Thm_CarbonPricingTraffic_section_7_price_corridor_separate_steps_multi_period_delay
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz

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
    (α : ℝ) (hα : 0 < α) (hακ : α * κ ≤ 1)
    (hαC : α * (∑ j, w j * ∑ ip, g j ip ^ 2) ^ 2 ≤ κ * μ ^ 2)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j) (d : ℕ)
    (hstep : ∀ k j, lam (k + 1) j = min (hi j) (max (lo j)
      (lam k j + α * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam (k - d))) - B j))))
    (q β : ℝ) (hq : q = Real.sqrt (1 - α * κ))
    (hβ : β = α * (∑ j, w j * ∑ ip, g j ip ^ 2) / μ) :
    (∀ ρ : ℝ, 0 < ρ → ρ ≤ 1 → (q + β) * ρ ^ d + β ≤ ρ ^ (d + 1) →
      ∀ n, μ * Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2) ≤ Real.sqrt (∑ j, w j * ∑ ip, g j ip ^ 2) * (ρ ^ n * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2 / w j))) ∧
    (q + 2 * β < 1 →
      Filter.Tendsto (fun n => ∑ ip, (xs (lam n) ip - xstar ip) ^ 2) Filter.atTop (nhds 0) ∧
      (∀ j, Filter.Tendsto (fun n => Inst.totalExt (Inst.constExt g) j (xs (lam n)))
        Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xstar))) ∧
      (∀ j, ls j < hi j → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop,
        Inst.totalExt (Inst.constExt g) j (xs (lam n)) ≤ B j + ε) ∧
      (∀ j, lo j < ls j → ∀ ε : ℝ, 0 < ε → ∀ᶠ n in Filter.atTop,
        B j - ε ≤ Inst.totalExt (Inst.constExt g) j (xs (lam n)))) := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k =>
      rw [hstep k j]
      exact le_min ((hlo j).trans ((hlsb j).1.trans (hlsb j).2)) ((hlo j).trans (le_max_left _ _))
  have hls : ∀ j, 0 ≤ ls j := fun j => (hlo j).trans (hlsb j).1
  obtain ⟨hrate, hconv⟩ := section_7_price_corridor_separate_steps_multi_period_delay N τ μ hμ hsm g B w hw xs hxs ls xstar hxstar lo hi hlo hlsb hup hdown κ hκ α hα hακ hαC lam h0 d hstep q β hq hβ
  set Cw := (∑ j, w j * ∑ ip, g j ip ^ 2) with hCw
  have hCw0 : 0 ≤ Cw := Finset.sum_nonneg fun j _ => mul_nonneg (hw j).le
    (Finset.sum_nonneg fun ip _ => sq_nonneg _)
  -- equilibrium flows are Lipschitz in the price
  have hX : ∀ (l l' : J → ℝ) (x x' : N.Flow), x ∈ N.WE τ (Inst.constExt g) l →
      x' ∈ N.WE τ (Inst.constExt g) l' →
      μ * Real.sqrt (∑ ip, (x ip - x' ip) ^ 2) ≤
        Real.sqrt Cw * Real.sqrt (∑ j, (l j - l' j) ^ 2 / w j) := by
    intro l l' x x' hx hx'
    have hL := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g l' l x' x
      hx' hx).2
    have hcs' : ∀ ip, (∑ j, (l j - l' j) * g j ip) ^ 2 ≤
        (∑ j, (l j - l' j) ^ 2 / w j) * (∑ j, w j * g j ip ^ 2) := by
      intro ip
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun j => (l j - l' j) / Real.sqrt (w j)) (fun j => Real.sqrt (w j) * g j ip)
      have e1 : ∀ j, (l j - l' j) / Real.sqrt (w j) * (Real.sqrt (w j) * g j ip) =
          (l j - l' j) * g j ip := fun j => by
        have := Real.sqrt_pos.mpr (hw j)
        field_simp
      have e2 : ∀ j, ((l j - l' j) / Real.sqrt (w j)) ^ 2 = (l j - l' j) ^ 2 / w j :=
        fun j => by rw [div_pow, Real.sq_sqrt (hw j).le]
      have e3 : ∀ j, (Real.sqrt (w j) * g j ip) ^ 2 = w j * g j ip ^ 2 :=
        fun j => by rw [mul_pow, Real.sq_sqrt (hw j).le]
      simp only [e1, e2, e3] at h
      exact h
    have hsumip : ∑ ip, (∑ j, (l j - l' j) * g j ip) ^ 2 ≤ (∑ j, (l j - l' j) ^ 2 / w j) * Cw := by
      calc ∑ ip, (∑ j, (l j - l' j) * g j ip) ^ 2
          ≤ ∑ ip, (∑ j, (l j - l' j) ^ 2 / w j) * (∑ j, w j * g j ip ^ 2) :=
            Finset.sum_le_sum fun ip _ => hcs' ip
        _ = (∑ j, (l j - l' j) ^ 2 / w j) * Cw := by
            rw [← Finset.mul_sum, hCw, Finset.sum_comm]
            congr 1
            exact Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
    rw [← Real.sqrt_mul hCw0, mul_comm Cw]
    rw [show μ * Real.sqrt (∑ ip, (x ip - x' ip) ^ 2) =
        Real.sqrt (μ ^ 2 * ∑ ip, (x ip - x' ip) ^ 2) by
      rw [Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le]]
    exact Real.sqrt_le_sqrt (hL.trans hsumip)
  have hpt : ∀ n, μ * Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2) ≤ Real.sqrt Cw * Real.sqrt (∑ j, (lam n j - ls j) ^ 2 / w j) :=
    fun n => hX (lam n) ls (xs (lam n)) xstar (hxs _ (hnn n)) hxstar
  refine ⟨fun ρ hρ0 hρ1 hρd n => (hpt n).trans
    (mul_le_mul_of_nonneg_left (hrate ρ hρ0 hρ1 hρd n) (Real.sqrt_nonneg _)), fun hlt => ?_⟩
  obtain ⟨-, hs⟩ := hconv hlt
  have hXt : Filter.Tendsto (fun n => Real.sqrt (∑ ip, (xs (lam n) ip - xstar ip) ^ 2)) Filter.atTop (nhds 0) := by
    have h1 := (hs.const_mul (Real.sqrt Cw)).div_const μ
    rw [mul_zero, zero_div] at h1
    refine squeeze_zero (fun n => Real.sqrt_nonneg _) (fun n => ?_) h1
    rw [le_div_iff₀ hμ, mul_comm]
    exact hpt n
  have hflow : Filter.Tendsto (fun n => ∑ ip, (xs (lam n) ip - xstar ip) ^ 2) Filter.atTop (nhds 0) := by
    have h2 := hXt.pow 2
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at h2
    refine h2.congr fun n => ?_
    rw [Real.sq_sqrt (Finset.sum_nonneg fun ip _ => sq_nonneg _)]
  have hsq0 : ∀ a : ℕ → ℝ, Filter.Tendsto (fun k => a k ^ 2) Filter.atTop (nhds 0) →
      Filter.Tendsto a Filter.atTop (nhds 0) := by
    intro a h1
    have h2 := (Real.continuous_sqrt.tendsto 0).comp h1
    simp only [Function.comp_def, Real.sqrt_sq_eq_abs, Real.sqrt_zero] at h2
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using h2
  have hco : ∀ ip, Filter.Tendsto (fun k => xs (lam k) ip) Filter.atTop (nhds (xstar ip)) := by
    intro ip
    have h1 : Filter.Tendsto (fun k => (xs (lam k) ip - xstar ip) ^ 2) Filter.atTop (nhds 0) :=
      squeeze_zero (fun k => sq_nonneg _)
        (fun k => Finset.single_le_sum (f := fun i => (xs (lam k) i - xstar i) ^ 2)
          (fun i _ => sq_nonneg _) (Finset.mem_univ ip)) hflow
    have h3 := hsq0 _ h1
    rw [tendsto_zero_iff_norm_tendsto_zero] at h3
    rw [tendsto_iff_norm_sub_tendsto_zero]
    exact h3
  have hGt : ∀ j, Filter.Tendsto (fun k => Inst.totalExt (Inst.constExt g) j (xs (lam k)))
      Filter.atTop (nhds (Inst.totalExt (Inst.constExt g) j xstar)) := by
    intro j
    simp only [Inst.totalExt, Inst.constExt]
    exact tendsto_finsetSum _ fun ip _ => (hco ip).const_mul _
  refine ⟨hflow, hGt, fun j hj ε hε => ?_, fun j hj ε hε => ?_⟩
  · have hlt : Inst.totalExt (Inst.constExt g) j xstar < B j + ε := by
      have := hdown j hj; linarith
    exact ((hGt j).eventually (gt_mem_nhds hlt)).mono fun k hk => hk.le
  · have hlt : B j - ε < Inst.totalExt (Inst.constExt g) j xstar := by
      have := hup j hj; linarith
    exact ((hGt j).eventually (lt_mem_nhds hlt)).mono fun k hk => hk.le
