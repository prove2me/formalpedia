-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_residual_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T06:59:43.473246+00:00
-- url     : https://prove2.me/submissions/d271f88a-65cb-4c88-94c9-f5f523c0cdbf

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_02.hex_9d.Thm_CarbonPricingTraffic_lemma_4_1_strongly_monotone_lipschitz
import Theorems.hex_37.hex_65.Thm_CarbonPricingTraffic_lemma_4_1_emission_cocoercive

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g : J → N.Path → ℝ) (B : J → ℝ)
    (xs : (J → ℝ) → N.Flow) (hxs : ∀ l : J → ℝ, (∀ j, 0 ≤ l j) → xs l ∈ N.WE τ (Inst.constExt g) l)
    (lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlohi : ∀ j, lo j ≤ hi j)
    (α : ℝ) (hα : 0 < α) (hαC : α * (∑ j, ∑ ip, g j ip ^ 2) ≤ 2 * μ)
    (lam : ℕ → J → ℝ) (h0 : ∀ j, 0 ≤ lam 0 j)
    (hstep : ∀ k j, lam (k + 1) j =
      min (hi j) (max (lo j) (lam k j + α * (Inst.totalExt (Inst.constExt g) j (xs (lam k)) - B j)))) :
    ∀ k, ∑ j, (lam (k + 2) j - lam (k + 1) j) ^ 2 ≤ ∑ j, (lam (k + 1) j - lam k j) ^ 2 := by
  have hnn : ∀ k j, 0 ≤ lam k j := by
    intro k j
    cases k with
    | zero => exact h0 j
    | succ k => rw [hstep k j]; exact (hlo j).trans (le_min (hlohi j) (le_max_left _ _))
  have hclamp : ∀ j (a b : ℝ), |min (hi j) (max (lo j) a) - min (hi j) (max (lo j) b)| ≤ |a - b| := by
    intro j a b
    have h1 := abs_max_sub_max_le_abs a b (lo j)
    rw [max_comm a, max_comm b] at h1
    have h2 := abs_min_sub_min_le_max (hi j) (max (lo j) a) (hi j) (max (lo j) b)
    rw [sub_self, abs_zero] at h2
    exact h2.trans (max_le (abs_nonneg _) h1)
  set C := ∑ j, ∑ ip, g j ip ^ 2 with hC
  set Gt : J → N.Flow → ℝ := fun j x => Inst.totalExt (Inst.constExt g) j x with hGt
  intro k
  set l := lam k with hl
  set l' := lam (k + 1) with hl'
  set dG : J → ℝ := fun j => Gt j (xs l') - Gt j (xs l) with hdG
  set D := ∑ j, (l' j - l j) ^ 2 with hD
  set P := -∑ j, (l' j - l j) * dG j with hP
  set Q := ∑ j, dG j ^ 2 with hQ
  have hx := hxs l (hnn k)
  have hx' := hxs l' (hnn (k + 1))
  -- co-coercivity of the emission response between the two consecutive prices
  have hcoc : μ * Q ≤ C * P :=
    lemma_4_1_emission_cocoercive N τ μ hμ hsm g l l' (xs l) (xs l') hx hx'
  -- monotonicity (Lemma 4.1): P ≥ 0
  have hP0 : 0 ≤ P := by
    have h := (lemma_4_1_strongly_monotone_lipschitz N τ μ hμ hsm g l l' (xs l) (xs l') hx hx').1
    have : 0 ≤ μ * ∑ ip, (xs l' ip - xs l ip) ^ 2 :=
      mul_nonneg hμ.le (Finset.sum_nonneg fun _ _ => sq_nonneg _)
    linarith
  -- the clamp is nonexpansive coordinatewise
  have hproj : ∀ j, (lam (k + 2) j - l' j) ^ 2 ≤ ((l' j - l j) + α * dG j) ^ 2 := by
    intro j
    have e2 : lam (k + 2) j = min (hi j) (max (lo j) (l' j + α * (Gt j (xs l') - B j))) := hstep (k + 1) j
    have e1 : l' j = min (hi j) (max (lo j) (l j + α * (Gt j (xs l) - B j))) := hstep k j
    rw [e2]
    nth_rw 2 [e1]
    have h := hclamp j (l' j + α * (Gt j (xs l') - B j)) (l j + α * (Gt j (xs l) - B j))
    have heq : l' j + α * (Gt j (xs l') - B j) - (l j + α * (Gt j (xs l) - B j)) =
        (l' j - l j) + α * dG j := by
      simp only [hdG]; ring
    rw [heq] at h
    rw [← sq_abs, ← sq_abs ((l' j - l j) + α * dG j)]
    exact pow_le_pow_left₀ (abs_nonneg _) h 2
  have hexp : ∑ j, ((l' j - l j) + α * dG j) ^ 2 = D - 2 * α * P + α ^ 2 * Q := by
    simp only [hD, hP, hQ]
    rw [mul_neg, sub_neg_eq_add, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hsum : ∑ j, (lam (k + 2) j - l' j) ^ 2 ≤ D - 2 * α * P + α ^ 2 * Q := by
    rw [← hexp]
    exact Finset.sum_le_sum fun j _ => hproj j
  -- α² Q ≤ α² C P / μ ≤ 2 α P
  have h1 : μ * (α ^ 2 * Q) ≤ α ^ 2 * (C * P) := by
    have := mul_le_mul_of_nonneg_left hcoc (sq_nonneg α)
    linarith
  have h2 : α ^ 2 * (C * P) ≤ α * (2 * μ * P) := by
    have : α * C * P ≤ 2 * μ * P := mul_le_mul_of_nonneg_right hαC hP0
    nlinarith
  have h3 : μ * (α ^ 2 * Q) ≤ μ * (2 * α * P) := by nlinarith
  have h4 : α ^ 2 * Q ≤ 2 * α * P := le_of_mul_le_mul_left h3 hμ
  have hgoal : ∑ j, (lam (k + 2) j - l' j) ^ 2 ≤ D := by linarith
  exact hgoal
