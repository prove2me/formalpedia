-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_separate_steps_ergodic
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:43:54.065898+00:00
-- url     : https://prove2.me/submissions/1b4fa8b4-5ff9-4578-bbe9-6ca287494977

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_0e.hex_5f.Thm_CarbonPricingTraffic_section_7_price_corridor_trial_and_error_separate_steps

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ) (α : J → ℝ) (hα : ∀ j, 0 < α j)
    (hαC : ∑ j, α j * ∑ ip, g j ip ^ 2 ≤ 2 * μ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (ls : J → ℝ) (xstar : N.Flow)
    (hxstar : xstar ∈ N.WE τ (Inst.constExt g) ls)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlsb : ∀ j, lo j ≤ ls j ∧ ls j ≤ hi j)
    (hup : ∀ j, lo j < ls j → B j ≤ Inst.totalExt (Inst.constExt g) j xstar)
    (hdown : ∀ j, ls j < hi j → Inst.totalExt (Inst.constExt g) j xstar ≤ B j)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α j * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j))))
    (n : ℕ) (hn : 0 < n) :
    let c := 2 * μ - ∑ j, α j * ∑ ip, g j ip ^ 2
    let xbar : N.Flow := fun ip => (∑ k ∈ Finset.range n, xs (lam k) ip) / n
    (n : ℝ) * c * ∑ ip, (xbar ip - xstar ip) ^ 2 ≤ ∑ j, (lam 0 j - ls j) ^ 2 / α j ∧
    ∀ j, (n : ℝ) * c *
      (Inst.totalExt (Inst.constExt g) j xbar - Inst.totalExt (Inst.constExt g) j xstar) ^ 2 ≤
      (∑ ip, g j ip ^ 2) * ∑ j, (lam 0 j - ls j) ^ 2 / α j := by
  intro c xbar
  set C := ∑ j, α j * ∑ ip, g j ip ^ 2 with hC
  set E : ℕ → ℝ := fun k => ∑ ip, (xs (lam k) ip - xstar ip) ^ 2 with hE
  set D : ℕ → ℝ := fun k => ∑ j, (lam k j - ls j) ^ 2 / α j with hD
  have hE0 : ∀ k, 0 ≤ E k := fun k => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hD0 : ∀ k, 0 ≤ D k := fun k => Finset.sum_nonneg fun j _ =>
    div_nonneg (sq_nonneg _) (hα j).le
  have hc0 : 0 ≤ c := by simp only [c]; linarith
  have hF := (section_7_price_corridor_trial_and_error_separate_steps N τ μ hμ hsm g B α hα xs hxs
    ls xstar hxstar lo hi hlo hlsb hup hdown lam h0 hstep).1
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
  have hK : 0 ≤ ∑ ip, g j ip ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hnc : 0 ≤ (n : ℝ) * c := mul_nonneg hnR.le hc0
  calc (n : ℝ) * c *
      (Inst.totalExt (Inst.constExt g) j xbar - Inst.totalExt (Inst.constExt g) j xstar) ^ 2
      ≤ (n : ℝ) * c * ((∑ ip, g j ip ^ 2) * Fd) :=
        mul_le_mul_of_nonneg_left hcsj hnc
    _ = (∑ ip, g j ip ^ 2) * ((n : ℝ) * c * Fd) := by ring
    _ ≤ (∑ ip, g j ip ^ 2) * D 0 := mul_le_mul_of_nonneg_left part1 hK
