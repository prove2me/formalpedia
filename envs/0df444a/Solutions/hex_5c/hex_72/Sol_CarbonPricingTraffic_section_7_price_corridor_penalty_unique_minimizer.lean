-- Prove2me | solution 1 for CarbonPricingTraffic.section_7_price_corridor_penalty_unique_minimizer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:41:54.500492+00:00
-- url     : https://prove2.me/submissions/fe41af16-bdb2-4338-b0e9-f07e7f6bd788

import Mathlib
import Definitions.hex_0e.hex_42.Def_CarbonPricingTraffic_Model
import Theorems.hex_29.hex_ed.Thm_CarbonPricingTraffic_lemma_3_1
import Theorems.hex_3f.hex_45.Thm_CarbonPricingTraffic_section_7_price_corridor_equilibrium_exists

open CarbonPricingTraffic in
theorem solution (N : Inst) {J : Type} [Fintype J]
    (τ : N.Flow → N.Flow) (hτ : ContinuousOn τ N.feasible) (Φ : N.Flow → ℝ) (μ : ℝ) (hμ : 0 < μ)
    (hΦ : ∀ x ∈ N.feasible, ∀ y ∈ N.feasible,
      Φ x + ∑ ip, τ x ip * (y ip - x ip) + μ / 2 * ∑ ip, (y ip - x ip) ^ 2 ≤ Φ y)
    (g : J → N.Path → ℝ) (B lo hi : J → ℝ) (hlo : ∀ j, 0 ≤ lo j) (hlohi : ∀ j, lo j ≤ hi j) :
    ∃ x ∈ N.feasible, (∃ l : J → ℝ, (∀ j, lo j ≤ l j ∧ l j ≤ hi j) ∧
        x ∈ N.WE τ (Inst.constExt g) l ∧
        (∀ j, lo j < l j → B j ≤ Inst.totalExt (Inst.constExt g) j x) ∧
        (∀ j, l j < hi j → Inst.totalExt (Inst.constExt g) j x ≤ B j)) ∧
      ∀ y ∈ N.feasible,
        Φ x + ∑ j, (lo j * Inst.totalExt (Inst.constExt g) j x +
            (hi j - lo j) * max 0 (Inst.totalExt (Inst.constExt g) j x - B j)) +
          μ / 2 * ∑ ip, (y ip - x ip) ^ 2 ≤
        Φ y + ∑ j, (lo j * Inst.totalExt (Inst.constExt g) j y +
            (hi j - lo j) * max 0 (Inst.totalExt (Inst.constExt g) j y - B j)) := by
  obtain ⟨l, hl, x, hx, hup, hdown⟩ :=
    section_7_price_corridor_equilibrium_exists N τ hτ g B lo hi hlo hlohi
  refine ⟨x, hx.1, ⟨l, hl, hx, hup, hdown⟩, ?_⟩
  intro y hy
  set G : J → N.Flow → ℝ := fun j z => Inst.totalExt (Inst.constExt g) j z with hG
  have hxF : x ∈ N.feasible := hx.1
  -- variational inequality for the priced costs
  have hvi := (lemma_3_1 N (Inst.pricedCost τ (Inst.constExt g) l) x hxF).mp hx y hy
  have hsplit : ∑ ip, Inst.pricedCost τ (Inst.constExt g) l x ip * (y ip - x ip) =
      ∑ ip, τ x ip * (y ip - x ip) + ∑ j, l j * (G j y - G j x) := by
    simp only [Inst.pricedCost, Inst.constExt, hG, Inst.totalExt, add_mul,
      Finset.sum_add_distrib, Finset.sum_mul, Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun ip _ => by ring
  have hpot := hΦ x hxF y hy
  have hmain : Φ x + ∑ j, l j * G j x + μ / 2 * ∑ ip, (y ip - x ip) ^ 2 ≤
      Φ y + ∑ j, l j * G j y := by
    have : ∑ j, l j * (G j y - G j x) = ∑ j, l j * G j y - ∑ j, l j * G j x := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    linarith
  -- per-pollutant identities
  have hxeq : ∀ j, lo j * G j x + (hi j - lo j) * max 0 (G j x - B j) =
      l j * G j x - (l j - lo j) * B j := by
    intro j
    obtain ⟨h1, h2⟩ := hl j
    rcases lt_trichotomy (G j x) (B j) with hlt | heq | hgt
    · have hl' : l j = lo j := by
        by_contra hne
        have := hup j (lt_of_le_of_ne h1 (Ne.symm hne))
        simp only [hG] at hlt; linarith
      rw [max_eq_left (by linarith), hl']; ring
    · rw [heq, sub_self, max_self]; ring
    · have hh : l j = hi j := by
        by_contra hne
        have := hdown j (lt_of_le_of_ne h2 hne)
        simp only [hG] at hgt; linarith
      rw [max_eq_right (by linarith), hh]; ring
  have hyge : ∀ j, l j * G j y - (l j - lo j) * B j ≤
      lo j * G j y + (hi j - lo j) * max 0 (G j y - B j) := by
    intro j
    obtain ⟨h1, h2⟩ := hl j
    rcases le_total (G j y) (B j) with h | h
    · rw [max_eq_left (by linarith)]
      nlinarith
    · rw [max_eq_right (by linarith)]
      nlinarith
  have e1 : ∑ j, (lo j * G j x + (hi j - lo j) * max 0 (G j x - B j)) =
      ∑ j, l j * G j x - ∑ j, (l j - lo j) * B j := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => hxeq j
  have e2 : ∑ j, l j * G j y - ∑ j, (l j - lo j) * B j ≤
      ∑ j, (lo j * G j y + (hi j - lo j) * max 0 (G j y - B j)) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum fun j _ => hyge j
  change Φ x + ∑ j, (lo j * G j x + (hi j - lo j) * max 0 (G j x - B j)) +
      μ / 2 * ∑ ip, (y ip - x ip) ^ 2 ≤
    Φ y + ∑ j, (lo j * G j y + (hi j - lo j) * max 0 (G j y - B j))
  linarith
