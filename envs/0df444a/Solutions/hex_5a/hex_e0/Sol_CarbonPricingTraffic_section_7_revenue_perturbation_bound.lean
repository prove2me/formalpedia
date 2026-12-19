-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_revenue_perturbation_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:34:36.96128+00:00
-- url     : https://prove2.me/submissions/c60783aa-0c30-4d57-b60d-27f006e675a0

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_d9.hex_5a.Thm_CarbonPricingTraffic_lemma_4_1_weighted_lipschitz

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J] [DecidableEq J]
    (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g0 : J → N.Path → ℝ) (w : J → ℝ) (hw : ∀ j, 0 < w j)
    (ls : J → ℝ) (xstar : N.Flow) (hxstar : xstar ∈ N.WE τ (Inst.constExt g0) ls)
    (l : J → ℝ) (x : N.Flow) (hx : x ∈ N.WE τ (Inst.constExt g0) l) :
    |∑ j, l j * Inst.totalExt (Inst.constExt g0) j x -
        ∑ j, ls j * Inst.totalExt (Inst.constExt g0) j xstar| ≤
      (∑ j, (Real.sqrt (w j) * |Inst.totalExt (Inst.constExt g0) j xstar| +
          |ls j| * (Real.sqrt (∑ ip, g0 j ip ^ 2) * Real.sqrt (∑ i, w i * ∑ ip, g0 i ip ^ 2) / μ))) *
          Real.sqrt (∑ j, (l j - ls j) ^ 2 / w j) +
        (∑ j, Real.sqrt (w j) *
          (Real.sqrt (∑ ip, g0 j ip ^ 2) * Real.sqrt (∑ i, w i * ∑ ip, g0 i ip ^ 2) / μ)) *
          Real.sqrt (∑ j, (l j - ls j) ^ 2 / w j) ^ 2 := by
  set s := Real.sqrt (∑ j, (l j - ls j) ^ 2 / w j) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set L : J → ℝ := fun j => Real.sqrt (∑ ip, g0 j ip ^ 2) * Real.sqrt (∑ i, w i * ∑ ip, g0 i ip ^ 2) / μ
    with hL
  have hL0 : ∀ j, 0 ≤ L j := fun j => by positivity
  set G : J → N.Flow → ℝ := fun j y => Inst.totalExt (Inst.constExt g0) j y with hG
  have hW := (lemma_4_1_weighted_lipschitz N τ μ hμ hsm g0 w hw ls l xstar x hxstar hx).2
  have hdG : ∀ j, |G j x - G j xstar| ≤ L j * s := by
    intro j
    have h1 := hW j
    rw [hL, div_mul_eq_mul_div, le_div_iff₀ hμ]
    change μ * |G j x - G j xstar| ≤ _ at h1
    linarith
  have hdl : ∀ j, |l j - ls j| ≤ Real.sqrt (w j) * s := by
    intro j
    have h1 : (l j - ls j) ^ 2 / w j ≤ ∑ i, (l i - ls i) ^ 2 / w i :=
      Finset.single_le_sum (f := fun i => (l i - ls i) ^ 2 / w i)
        (fun i _ => div_nonneg (sq_nonneg _) (hw i).le) (Finset.mem_univ j)
    have h2 : (l j - ls j) ^ 2 ≤ (Real.sqrt (w j) * s) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (hw j).le, hs,
        Real.sq_sqrt (Finset.sum_nonneg fun i _ => div_nonneg (sq_nonneg _) (hw i).le)]
      rw [div_le_iff₀ (hw j)] at h1
      linarith
    have h3 := Real.abs_le_sqrt h2
    rwa [Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg _) hs0)] at h3
  have hterm : ∀ j, |l j * G j x - ls j * G j xstar| ≤
      Real.sqrt (w j) * s * (|G j xstar| + L j * s) + |ls j| * (L j * s) := by
    intro j
    have e : l j * G j x - ls j * G j xstar = (l j - ls j) * G j x + ls j * (G j x - G j xstar) := by
      ring
    have hGx : |G j x| ≤ |G j xstar| + L j * s := by
      have := abs_sub_abs_le_abs_sub (G j x) (G j xstar)
      linarith [hdG j]
    rw [e]
    calc |(l j - ls j) * G j x + ls j * (G j x - G j xstar)|
        ≤ |(l j - ls j) * G j x| + |ls j * (G j x - G j xstar)| := abs_add_le _ _
      _ = |l j - ls j| * |G j x| + |ls j| * |G j x - G j xstar| := by rw [abs_mul, abs_mul]
      _ ≤ Real.sqrt (w j) * s * (|G j xstar| + L j * s) + |ls j| * (L j * s) := by
          have a1 := mul_le_mul (hdl j) hGx (abs_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) hs0)
          have a2 := mul_le_mul_of_nonneg_left (hdG j) (abs_nonneg (ls j))
          linarith
  calc |∑ j, l j * G j x - ∑ j, ls j * G j xstar|
      = |∑ j, (l j * G j x - ls j * G j xstar)| := by rw [Finset.sum_sub_distrib]
    _ ≤ ∑ j, |l j * G j x - ls j * G j xstar| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, (Real.sqrt (w j) * s * (|G j xstar| + L j * s) + |ls j| * (L j * s)) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ = (∑ j, (Real.sqrt (w j) * |G j xstar| + |ls j| * L j)) * s +
          (∑ j, Real.sqrt (w j) * L j) * s ^ 2 := by
        rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun j _ => by ring
