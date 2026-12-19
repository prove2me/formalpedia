-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_robust_misspecified_factors
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T22:40:09.656739+00:00
-- url     : https://prove2.me/submissions/d24ace87-87be-4f61-8f0f-61424952b50c

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_29.hex_ed.Thm_CarbonPricingTraffic_lemma_3_1

namespace CarbonPricingTraffic.RM

lemma vi_of_we1 (N : Inst) (τ : N.Flow → N.Flow) (g : N.Path → ℝ) (l : ℝ) (x : N.Flow)
    (hx : x ∈ N.WE1 τ g l) (y : N.Flow) (hy : y ∈ N.feasible) :
    0 ≤ ∑ ip, (τ x ip + l * g ip) * (y ip - x ip) := by
  have hvi := (lemma_3_1 N _ x hx.1).mp hx y hy
  simpa only [Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton] using hvi

end CarbonPricingTraffic.RM

open CarbonPricingTraffic in
theorem solution (N : Inst) (τ : N.Flow → N.Flow) (μ : ℝ) (hμ : 0 < μ)
    (hsm : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      μ * ∑ ip, (x ip - y ip) ^ 2 ≤ ∑ ip, (τ x ip - τ y ip) * (x ip - y ip))
    (g ghat : N.Path → ℝ) (l : ℝ) (x y : N.Flow)
    (hx : x ∈ N.WE1 τ ghat l) (hy : y ∈ N.WE1 τ g l) :
    ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) ≤ l * ∑ ip, (g ip - ghat ip) * (x ip - y ip) ∧
    μ ^ 2 * ∑ ip, (x ip - y ip) ^ 2 ≤ l ^ 2 * ∑ ip, (g ip - ghat ip) ^ 2 ∧
    μ ^ 2 * (N.G1 g x - N.G1 g y) ^ 2 ≤
      l ^ 2 * (∑ ip, (g ip - ghat ip) ^ 2) * ∑ ip, g ip ^ 2 := by
  have h1 := RM.vi_of_we1 N τ ghat l x hx y hy.1
  have h2 := RM.vi_of_we1 N τ g l y hy x hx.1
  have hmono : ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) ≤
      l * ∑ ip, (g ip - ghat ip) * (x ip - y ip) := by
    have e : ∑ ip, (τ x ip + l * ghat ip) * (y ip - x ip) +
        ∑ ip, (τ y ip + l * g ip) * (x ip - y ip) =
        l * ∑ ip, (g ip - ghat ip) * (x ip - y ip) -
          ∑ ip, (τ x ip - τ y ip) * (x ip - y ip) := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl; intro ip _; ring
    linarith
  set D := ∑ ip, (x ip - y ip) ^ 2 with hD
  set E := ∑ ip, (g ip - ghat ip) ^ 2 with hE
  set P := ∑ ip, (g ip - ghat ip) * (x ip - y ip) with hP
  have hD0 : 0 ≤ D := Finset.sum_nonneg fun ip _ => sq_nonneg _
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun ip _ => sq_nonneg _
  have hCS : P ^ 2 ≤ E * D := by
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun ip => g ip - ghat ip)
      (fun ip => x ip - y ip)
    simpa [hP, hE, hD] using this
  have hsd : μ * D ≤ l * P := (hsm x hx.1 y hy.1).trans hmono
  have hflow : μ ^ 2 * D ≤ l ^ 2 * E := by
    rcases eq_or_lt_of_le hD0 with h0 | hpos
    · rw [← h0]; nlinarith [sq_nonneg l]
    · have hμD : 0 ≤ μ * D := by positivity
      have : (μ * D) ^ 2 ≤ (l * P) ^ 2 := by
        exact pow_le_pow_left₀ hμD hsd 2
      have : μ ^ 2 * D * D ≤ l ^ 2 * E * D := by
        nlinarith [sq_nonneg l]
      have := le_of_mul_le_mul_right this hpos
      linarith
  refine ⟨hmono, hflow, ?_⟩
  have hG : N.G1 g x - N.G1 g y = ∑ ip, g ip * (x ip - y ip) := by
    simp only [Inst.G1, ← Finset.sum_sub_distrib, mul_sub]
  have hCS2 : (N.G1 g x - N.G1 g y) ^ 2 ≤ (∑ ip, g ip ^ 2) * D := by
    rw [hG]
    have := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ g (fun ip => x ip - y ip)
    simpa [hD] using this
  have hg2 : 0 ≤ ∑ ip, g ip ^ 2 := Finset.sum_nonneg fun ip _ => sq_nonneg _
  calc μ ^ 2 * (N.G1 g x - N.G1 g y) ^ 2 ≤ μ ^ 2 * ((∑ ip, g ip ^ 2) * D) :=
        mul_le_mul_of_nonneg_left hCS2 (sq_nonneg μ)
    _ = (∑ ip, g ip ^ 2) * (μ ^ 2 * D) := by ring
    _ ≤ (∑ ip, g ip ^ 2) * (l ^ 2 * E) := mul_le_mul_of_nonneg_left hflow hg2
    _ = l ^ 2 * E * ∑ ip, g ip ^ 2 := by ring
