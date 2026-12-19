-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps_variable_scale_ergodic_budget_violation
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:12:11.945728+00:00
-- url     : https://prove2.me/submissions/603aaf23-12d0-494b-b137-9c3a518877e2

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_c2.hex_be.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error_separate_steps_variable_scale

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (η : ℕ → ℝ) (hη : ∀ k, 0 < η k) (hηC : ∀ k, η k * ∑ j, w j * ∑ ip, g j ip ^ 2 ≤ μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + η k * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    ∀ n : ℕ, 0 < n →
      let H := ∑ k ∈ Finset.range n, η k
      let xbar : N.Flow := fun ip => (∑ k ∈ Finset.range n, η k * xs (lam k) ip) / H
      xbar ∈ N.feasible ∧
      ∀ j, H * w j * (Inst.totalExt (Inst.constExt g) j xbar - B j) ≤
        2 * Real.sqrt (w j * ∑ j, (lam 0 j - ls j) ^ 2 / w j) := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact le_max_left _ _
  -- weighted Fejér monotonicity from the variable-scale descent inequality
  have hvs := (section_7_multi_pollutant_trial_and_error_separate_steps_variable_scale N τ μ hμ hsm
    g B w hw η hη hηC xs hxs ls hls xstar hxstar hB hcs lam h0 hstep).1
  have hfej : ∀ n, ∑ j, (lam n j - ls j) ^ 2 / w j ≤ ∑ j, (lam 0 j - ls j) ^ 2 / w j := by
    intro n
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have h1 := hvs n
      have h2 : 0 ≤ η n * μ * ∑ ip, (xs (lam n) ip - xstar ip) ^ 2 :=
        mul_nonneg (mul_nonneg (hη n).le hμ.le) (Finset.sum_nonneg fun _ _ => sq_nonneg _)
      linarith
  -- telescoping: the price increase dominates the scaled excess emissions
  have htel : ∀ n j, w j * ∑ k ∈ Finset.range n,
      η k * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j) ≤ lam n j - lam 0 j := by
    intro n j
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, hstep n j]
      have := le_max_right 0 (lam n j + η n * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam n)) - B j))
      have e : w j * (η n * (Inst.totalExt (Inst.constExt g) j (xs (lam n)) - B j)) =
          η n * w j * (Inst.totalExt (Inst.constExt g) j (xs (lam n)) - B j) := by ring
      linarith
  -- the price increase is at most twice the weighted initial distance
  have hbound : ∀ n j, lam n j - lam 0 j ≤ 2 * Real.sqrt (w j * ∑ j, (lam 0 j - ls j) ^ 2 / w j) := by
    intro n j
    have hcoord : ∀ m, (lam m j - ls j) ^ 2 ≤ w j * ∑ j, (lam m j - ls j) ^ 2 / w j := by
      intro m
      have h := Finset.single_le_sum (f := fun j => (lam m j - ls j) ^ 2 / w j)
        (fun j _ => div_nonneg (sq_nonneg _) (hw j).le) (Finset.mem_univ j)
      have e : (lam m j - ls j) ^ 2 = w j * ((lam m j - ls j) ^ 2 / w j) := by
        field_simp [(hw j).ne']
      rw [e]
      exact mul_le_mul_of_nonneg_left h (hw j).le
    have h1 : |lam n j - ls j| ≤ Real.sqrt (w j * ∑ j, (lam n j - ls j) ^ 2 / w j) :=
      Real.abs_le_sqrt (hcoord n)
    have h2 : |lam 0 j - ls j| ≤ Real.sqrt (w j * ∑ j, (lam 0 j - ls j) ^ 2 / w j) :=
      Real.abs_le_sqrt (hcoord 0)
    have h3 := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hfej n) (hw j).le)
    have h4 := le_abs_self (lam n j - ls j)
    have h5 := neg_abs_le (lam 0 j - ls j)
    linarith
  intro n hn H xbar
  have hHpos : 0 < H := Finset.sum_pos (fun k _ => hη k) ⟨0, Finset.mem_range.2 hn⟩
  have hH' : H ≠ 0 := hHpos.ne'
  have hfeas : ∀ k, xs (lam k) ∈ N.feasible := fun k => (hxs _ (hnn k)).1
  refine ⟨⟨fun ip => ?_, fun i => ?_⟩, fun j => ?_⟩
  · exact div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (hη k).le ((hfeas k).1 ip)) hHpos.le
  · simp only [xbar]
    rw [← Finset.sum_div, Finset.sum_comm]
    have : ∀ k ∈ Finset.range n, ∑ p : N.P i, η k * xs (lam k) ⟨i, p⟩ = η k * N.d i := by
      intro k _
      rw [← Finset.mul_sum, (hfeas k).2 i]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
    field_simp
    simp only [H]; ring
  · have hG : Inst.totalExt (Inst.constExt g) j xbar =
        (∑ k ∈ Finset.range n, η k * Inst.totalExt (Inst.constExt g) j (xs (lam k))) / H := by
      simp only [xbar, Inst.totalExt, Inst.constExt]
      simp only [Finset.sum_div, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun ip _ => ?_
      ring
    have hS : ∑ k ∈ Finset.range n, η k * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j) =
        ∑ k ∈ Finset.range n, η k * Inst.totalExt (Inst.constExt g) j (xs (lam k)) - H * B j := by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, H]
    have e : H * w j * (Inst.totalExt (Inst.constExt g) j xbar - B j) =
        w j * ∑ k ∈ Finset.range n, η k * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j) := by
      rw [hG, hS]
      field_simp
    rw [e]
    exact (htel n j).trans (hbound n j)
