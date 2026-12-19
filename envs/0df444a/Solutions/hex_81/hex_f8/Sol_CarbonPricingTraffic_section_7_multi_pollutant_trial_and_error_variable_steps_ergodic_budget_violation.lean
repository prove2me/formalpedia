-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_variable_steps_ergodic_budget_violation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:07:50.304848+00:00
-- url     : https://prove2.me/submissions/7abe7d6a-48ba-4700-8541-69acd721d995

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_b6.hex_5f.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_variable_step

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (α : ℕ → ℝ) (hα : ∀ k, 0 < α k) (hαC : ∀ k, α k * (∑ j, ∑ ip, g j ip ^ 2) ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α k * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n : ℕ, 0 < n →
      let A := ∑ k ∈ Finset.range n, α k
      let xbar : N.Flow := fun ip => (∑ k ∈ Finset.range n, α k * xs (lam k) ip) / A
      xbar ∈ N.feasible ∧
      ∀ j, A * (Inst.totalExt (Inst.constExt g) j xbar - B j) ≤
        2 * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact le_max_left _ _
  -- Fejér monotonicity from the variable-step descent inequality
  have hvs := (section_7_multi_pollutant_trial_and_error_variable_step N τ μ hμ hsm g B α hα hαC
    xs hxs ls hls xstar hxstar hB hcs lam h0 hstep).1
  have hfej : ∀ n, ∑ j, (lam n j - ls j) ^ 2 ≤ ∑ j, (lam 0 j - ls j) ^ 2 := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have h1 := hvs n
      have h2 : 0 ≤ α n * μ * ∑ ip, (xs (lam n) ip - xstar ip) ^ 2 :=
        mul_nonneg (mul_nonneg (hα n).le hμ.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      linarith
  -- telescoping: the price increase dominates the step-weighted excess emissions
  have htel : ∀ n j, ∑ k ∈ Finset.range n,
      α k * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j) ≤ lam n j - lam 0 j := by
    intro n j
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, hstep n j]
      have := le_max_right 0 (lam n j + α n * (Inst.totalExt (Inst.constExt g) j (xs (lam n)) - B j))
      linarith
  -- the price increase is at most twice the initial distance
  have hbound : ∀ n j, lam n j - lam 0 j ≤ 2 * Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) := by
    intro n j
    have h1 : |lam n j - ls j| ≤ Real.sqrt (∑ j, (lam n j - ls j) ^ 2) :=
      Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => (lam n j - ls j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    have h2 : |lam 0 j - ls j| ≤ Real.sqrt (∑ j, (lam 0 j - ls j) ^ 2) :=
      Real.abs_le_sqrt (Finset.single_le_sum (f := fun j => (lam 0 j - ls j) ^ 2)
        (fun _ _ => sq_nonneg _) (Finset.mem_univ j))
    have h3 := Real.sqrt_le_sqrt (hfej n)
    have h4 := le_abs_self (lam n j - ls j)
    have h5 := neg_abs_le (lam 0 j - ls j)
    linarith
  intro n hn A xbar
  have hApos : 0 < A := Finset.sum_pos (fun k _ => hα k) ⟨0, Finset.mem_range.2 hn⟩
  have hA' : A ≠ 0 := hApos.ne'
  have hfeas : ∀ k, xs (lam k) ∈ N.feasible := fun k => (hxs _ (hnn k)).1
  refine ⟨⟨fun ip => ?_, fun i => ?_⟩, fun j => ?_⟩
  · exact div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hα k).le ((hfeas k).1 ip)) hApos.le
  · simp only [xbar]
    rw [← Finset.sum_div, Finset.sum_comm]
    have : ∀ k ∈ Finset.range n, ∑ p : N.P i, α k * xs (lam k) ⟨i, p⟩ = α k * N.d i := by
      intro k _
      rw [← Finset.mul_sum, (hfeas k).2 i]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
    field_simp
    simp only [A]; ring
  · have hG : Inst.totalExt (Inst.constExt g) j xbar =
        (∑ k ∈ Finset.range n, α k * Inst.totalExt (Inst.constExt g) j (xs (lam k))) / A := by
      simp only [xbar, Inst.totalExt, Inst.constExt]
      simp only [Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ip _ => ?_
      ring
    have hS : ∑ k ∈ Finset.range n, α k * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j) =
        ∑ k ∈ Finset.range n, α k * Inst.totalExt (Inst.constExt g) j (xs (lam k)) - A * B j := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, A]
    have e : A * (Inst.totalExt (Inst.constExt g) j xbar - B j) =
        ∑ k ∈ Finset.range n, α k * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j) := by
      rw [hG, hS]
      field_simp
    rw [e]
    exact (htel n j).trans (hbound n j)
