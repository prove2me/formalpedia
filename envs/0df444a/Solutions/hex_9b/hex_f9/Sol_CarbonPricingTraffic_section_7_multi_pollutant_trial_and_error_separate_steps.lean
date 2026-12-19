-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_separate_steps
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:26:22.127484+00:00
-- url     : https://prove2.me/submissions/2ba07ba1-fcd7-4794-a88b-786f85a6879c

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : J → ℝ) (hα : ∀ j, 0 < α j)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))) :
    (∀ k, ∑ j, (lam (k + 1) j - ls j) ^ 2 / α j ≤ ∑ j, (lam k j - ls j) ^ 2 / α j -
      (2 * μ - ∑ j, α j * ∑ ip, g j ip ^ 2) * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) ∧
    (∑ j, α j * ∑ ip, g j ip ^ 2 < 2 * μ →
      Filter.Tendsto (fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2) Filter.atTop (nhds 0)) := by
  set C := ∑ j, α j * ∑ ip, g j ip ^ 2 with hC
  set Gt : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g) j x with hGt
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j; cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact le_max_left _ _
  -- the market price vector is a fixed point of the projected update
  have hfix : ∀ j, ls j = max 0 (ls j + α j * (Gt j xstar - B j)) := by
    intro j
    rcases lt_or_eq_of_le (hls j) with hpos | hz
    · have : B j - Gt j xstar = 0 := by
        rcases mul_eq_zero.mp (hcs j) with h | h
        · linarith
        · exact h
      have : Gt j xstar - B j = 0 := by linarith
      rw [this, mul_zero, add_zero, max_eq_right (hls j)]
    · rw [← hz, zero_add]
      have : α j * (Gt j xstar - B j) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (hα j).le (by linarith [hB j])
      rw [max_eq_left this]
  have step : ∀ k, ∑ j, (lam (k + 1) j - ls j) ^ 2 / α j ≤ ∑ j, (lam k j - ls j) ^ 2 / α j -
      (2 * μ - C) * ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 := by
    intro k
    set x := xs (lam k)
    have hx := hxs (lam k) (hnn k)
    set E := ∑ ip, (x ip - xstar ip) ^ 2
    -- nonexpansive projection, weighted
    have hne : ∀ j, (lam (k + 1) j - ls j) ^ 2 / α j ≤
        (lam k j - ls j) ^ 2 / α j + 2 * ((lam k j - ls j) * (Gt j x - Gt j xstar)) +
          α j * (Gt j x - Gt j xstar) ^ 2 := by
      intro j
      have hsq : (lam (k + 1) j - ls j) ^ 2 ≤
          ((lam k j - ls j) + α j * (Gt j x - Gt j xstar)) ^ 2 := by
        rw [hstep k j]
        conv_lhs => rw [hfix j]
        have h := abs_max_sub_max_le_abs (lam k j + α j * (Gt j x - B j))
          (ls j + α j * (Gt j xstar - B j)) 0
        rw [max_comm (lam k j + _) 0, max_comm (ls j + _) 0] at h
        have heq : lam k j + α j * (Gt j x - B j) - (ls j + α j * (Gt j xstar - B j)) =
            (lam k j - ls j) + α j * (Gt j x - Gt j xstar) := by ring
        rw [heq] at h
        calc _ = |max 0 (lam k j + α j * (Gt j x - B j)) -
              max 0 (ls j + α j * (Gt j xstar - B j))| ^ 2 := (sq_abs _).symm
          _ ≤ |(lam k j - ls j) + α j * (Gt j x - Gt j xstar)| ^ 2 :=
              pow_le_pow_left₀ (abs_nonneg _) h 2
          _ = _ := sq_abs _
      have hdiv := div_le_div_of_nonneg_right hsq (hα j).le
      have hexp : ((lam k j - ls j) + α j * (Gt j x - Gt j xstar)) ^ 2 / α j =
          (lam k j - ls j) ^ 2 / α j + 2 * ((lam k j - ls j) * (Gt j x - Gt j xstar)) +
            α j * (Gt j x - Gt j xstar) ^ 2 := by
        field_simp [(hα j).ne']
        ring
      linarith
    have h1 : ∑ j, (lam (k + 1) j - ls j) ^ 2 / α j ≤ ∑ j, (lam k j - ls j) ^ 2 / α j +
        2 * ∑ j, (lam k j - ls j) * (Gt j x - Gt j xstar) +
        ∑ j, α j * (Gt j x - Gt j xstar) ^ 2 := by
      calc _ ≤ ∑ j, ((lam k j - ls j) ^ 2 / α j + 2 * ((lam k j - ls j) * (Gt j x - Gt j xstar)) +
            α j * (Gt j x - Gt j xstar) ^ 2) := Finset.sum_le_sum fun j _ => hne j
        _ = _ := by
            rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    -- variational inequality (strong monotonicity)
    obtain ⟨h2, -⟩ := lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g ls (lam k) xstar x
      hxstar hx
    have h2' : μ * E ≤ -∑ j, (lam k j - ls j) * (Gt j x - Gt j xstar) := h2
    -- Cauchy–Schwarz, weighted
    have h3 : ∑ j, α j * (Gt j x - Gt j xstar) ^ 2 ≤ C * E := by
      rw [hC, Finset.sum_mul]
      refine Finset.sum_le_sum fun j _ => ?_
      have hd : Gt j x - Gt j xstar = ∑ ip, g j ip * (x ip - xstar ip) := by
        simp only [hGt, Inst.totalExt, Inst.constExt, ← Finset.sum_sub_distrib, mul_sub]
      rw [hd, mul_assoc]
      exact mul_le_mul_of_nonneg_left (Finset.sum_mul_sq_le_sq_mul_sq _ _ _) (hα j).le
    nlinarith
  refine ⟨step, fun hlt => ?_⟩
  set c := 2 * μ - C
  have hc : 0 < c := by simp only [c]; linarith
  set D : ℕ → ℝ := fun k => ∑ j, (lam k j - ls j) ^ 2 / α j
  set E : ℕ → ℝ := fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2
  have hE0 : ∀ k, 0 ≤ E k := fun k => Finset.sum_nonneg fun ip _ => sq_nonneg _
  have hD0 : ∀ k, 0 ≤ D k := fun k => Finset.sum_nonneg fun j _ =>
    div_nonneg (sq_nonneg _) (hα j).le
  have hpart : ∀ n, c * ∑ k ∈ Finset.range n, E k ≤ D 0 - D n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add]
      have := step n
      change D (n + 1) ≤ D n - c * E n at this
      linarith
  have hsum : Summable E := by
    apply summable_of_sum_range_le hE0 (c := D 0 / c)
    intro n
    rw [le_div_iff₀ hc]
    have := hpart n
    linarith [hD0 n]
  exact hsum.tendsto_atTop_zero
