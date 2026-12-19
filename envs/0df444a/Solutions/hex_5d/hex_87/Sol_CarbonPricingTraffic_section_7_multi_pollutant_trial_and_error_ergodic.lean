-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_multi_pollutant_trial_and_error_ergodic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:39:14.502801+00:00
-- url     : https://prove2.me/submissions/56e40e5d-1dfc-454e-a450-25248bbb6811

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_10.hex_3b.Thm_CarbonPricingTraffic_section_7_multi_pollutant_trial_and_error

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : ℝ) (hα : 0 < α)
    (hαC : α * ∑ j, ∑ ip, g j ip ^ 2 ≤ 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (hls : ∀ j, 0 ≤ ls j) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (hB : ∀ j, Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (hcs : ∀ j, ls j * (B j - Inst.totalExt (Inst.constExt g) j xstar) = 0)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      max 0 (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))
    (n : ℕ) (hn : 0 < n) :
    let c := α * (2 * μ - α * ∑ j, ∑ ip, g j ip ^ 2)
    let xbar : N.Flow := fun ip => (∑ k ∈ Finset.range n, xs (lam k) ip) / n
    (n : ℝ) * c * ∑ ip, (xbar ip - xstar ip) ^ 2 ≤ ∑ j, (lam 0 j - ls j) ^ 2 ∧
    ∀ j, (n : ℝ) * c * (max 0 (Inst.totalExt (Inst.constExt g) j xbar - B j)) ^ 2 ≤
      (∑ ip, g j ip ^ 2) * ∑ j, (lam 0 j - ls j) ^ 2 := by
  intro c xbar
  set C := ∑ j, ∑ ip, g j ip ^ 2 with hC
  set E : ℕ → ℝ := fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 with hE
  set D : ℕ → ℝ := fun k => ∑ j, (lam k j - ls j) ^ 2 with hD
  have hE0 : ∀ k, 0 ≤ E k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD0 : ∀ k, 0 ≤ D k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hc0 : 0 ≤ c := mul_nonneg hα.le (by linarith)
  have hF := (section_7_multi_pollutant_trial_and_error N τ μ hμ hsm g B α hα xs hxs
    ls hls xstar hxstar hB hcs lam h0 hstep).1
  have tele : ∀ m, c * ∑ k ∈ Finset.range m, E k ≤ D 0 - D m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add]
      have := hF m
      change D (m + 1) ≤ D m - c * E m at this
      linarith
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  -- Jensen / Cauchy–Schwarz for the time average
  have hjen : (n : ℝ) * ∑ ip, (xbar ip - xstar ip) ^ 2 ≤ ∑ k ∈ Finset.range n, E k := by
    have hpt : ∀ ip, (n : ℝ) * (xbar ip - xstar ip) ^ 2 ≤
        ∑ k ∈ Finset.range n, (xs (lam k) ip - xstar ip) ^ 2 := by
      intro ip
      have hx : xbar ip - xstar ip = (∑ k ∈ Finset.range n, (xs (lam k) ip - xstar ip)) / n := by
        simp only [xbar, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
          nsmul_eq_mul]
        field_simp
      rw [hx, div_pow]
      have hcs2 := sq_sum_le_card_mul_sum_sq (s := Finset.range n)
        (f := fun k => xs (lam k) ip - xstar ip)
      simp only [Finset.card_range] at hcs2
      rw [mul_div_assoc', div_le_iff₀ (by positivity)]
      nlinarith
    calc (n : ℝ) * ∑ ip, (xbar ip - xstar ip) ^ 2 = ∑ ip, (n : ℝ) * (xbar ip - xstar ip) ^ 2 :=
          Finset.mul_sum _ _ _
      _ ≤ ∑ ip, ∑ k ∈ Finset.range n, (xs (lam k) ip - xstar ip) ^ 2 :=
          Finset.sum_le_sum fun ip _ => hpt ip
      _ = ∑ k ∈ Finset.range n, E k := Finset.sum_comm
  have part1 : (n : ℝ) * c * ∑ ip, (xbar ip - xstar ip) ^ 2 ≤ D 0 := by
    have h1 := mul_le_mul_of_nonneg_left hjen hc0
    have h2 := tele n
    have h3 := hD0 n
    nlinarith
  refine ⟨part1, fun j => ?_⟩
  set Fd := ∑ ip, (xbar ip - xstar ip) ^ 2
  have hdiff : Inst.totalExt (Inst.constExt g) j xbar - Inst.totalExt (Inst.constExt g) j xstar =
      ∑ ip, g j ip * (xbar ip - xstar ip) := by
    simp only [Inst.totalExt, Inst.constExt, ← Finset.sum_sub_distrib, mul_sub]
  have hcsj : (Inst.totalExt (Inst.constExt g) j xbar - Inst.totalExt (Inst.constExt g) j xstar) ^ 2
      ≤ (∑ ip, g j ip ^ 2) * Fd := by
    rw [hdiff]; exact Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hmax : (max 0 (Inst.totalExt (Inst.constExt g) j xbar - B j)) ^ 2 ≤
      (Inst.totalExt (Inst.constExt g) j xbar - Inst.totalExt (Inst.constExt g) j xstar) ^ 2 := by
    have hBj := hB j
    rcases le_total (Inst.totalExt (Inst.constExt g) j xbar - B j) 0 with h | h
    · rw [max_eq_left h]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
        zero_pow]; exact sq_nonneg _
    · rw [max_eq_right h]
      apply pow_le_pow_left₀ h
      linarith
  have hK : 0 ≤ ∑ ip, g j ip ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnc : 0 ≤ (n : ℝ) * c := mul_nonneg hnR.le hc0
  calc (n : ℝ) * c * (max 0 (Inst.totalExt (Inst.constExt g) j xbar - B j)) ^ 2
      ≤ (n : ℝ) * c * ((∑ ip, g j ip ^ 2) * Fd) :=
        mul_le_mul_of_nonneg_left (hmax.trans hcsj) hnc
    _ = (∑ ip, g j ip ^ 2) * ((n : ℝ) * c * Fd) := by ring
    _ ≤ (∑ ip, g j ip ^ 2) * D 0 := mul_le_mul_of_nonneg_left part1 hK
