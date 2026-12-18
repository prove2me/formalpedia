-- Prove2me | solution 1 for CarbonPricingTraffic.section_5_3_market_price_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:58:50.579419+00:00
-- url     : https://prove2.me/submissions/e0ae4df7-d994-4393-beb4-0f8f68dc55f5

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_29.hex_ed.Thm_CarbonPricingTraffic_lemma_3_1

open CarbonPricingTraffic CarbonPricingTraffic.Inst in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (g0 : J → N.Path → ℝ) (B : J → ℝ) (price : J → ℝ)
    (hp : ∀ j, 0 ≤ price j) (x : N.Flow) (hx : x ∈ N.WE τ (Inst.constExt g0) price)
    (hslack : ∀ j, price j * (Inst.totalExt (Inst.constExt g0) j x - B j) = 0)
    (y : N.Flow) (hy : y ∈ N.feasible) :
    ∑ j, price j * (B j - Inst.totalExt (Inst.constExt g0) j y) ≤
        ∑ ip, τ x ip * (y ip - x ip) ∧
      (N.StrictlyRespects (Inst.constExt g0) B y →
        ∀ j, price j * (B j - Inst.totalExt (Inst.constExt g0) j y) ≤
          ∑ ip, τ x ip * (y ip - x ip)) := by
  classical
  set G : J → N.Flow → ℝ := fun j w => Inst.totalExt (Inst.constExt g0) j w with hGdef
  have hvi := (lemma_3_1 N _ x hx.1).1 hx y hy
  have hsplit : ∑ ip, pricedCost τ (constExt g0) price x ip * (y ip - x ip) =
      ∑ ip, τ x ip * (y ip - x ip) + ∑ j, price j * (G j y - G j x) := by
    simp only [pricedCost, constExt, hGdef, totalExt, add_mul, Finset.sum_add_distrib,
      Finset.sum_mul]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ip _ => by ring
  rw [hsplit] at hvi
  have hkey : ∑ j, price j * (G j y - G j x) = -∑ j, price j * (B j - G j y) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := hslack j
    change price j * (G j x - B j) = 0 at this
    linear_combination -this
  have h1 : ∑ j, price j * (B j - G j y) ≤ ∑ ip, τ x ip * (y ip - x ip) := by linarith
  refine ⟨h1, fun hyB j => ?_⟩
  have hnn : ∀ k, 0 ≤ price k * (B k - G k y) := fun k =>
    mul_nonneg (hp k) (sub_pos.2 (hyB k)).le
  have : price j * (B j - G j y) ≤ ∑ k, price k * (B k - G k y) :=
    Finset.single_le_sum (f := fun k => price k * (B k - G k y)) (fun k _ => hnn k)
      (Finset.mem_univ j)
  linarith
