-- Prove2me | solution 1 for YeGoel2026.order_preserved
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T06:17:32.600485+00:00
-- url     : https://prove2.me/submissions/bcd17033-1634-4aae-a779-2eb2342c49da

import Mathlib
import Definitions.hex_a6.hex_36.Def_YeGoel2026_Defs
set_option autoImplicit false

set_option autoImplicit false

open Finset

namespace YeGoel2026

theorem seenMass_pos {n : ℕ} (x μ : Fin n → ℝ) (hμ : ∀ k, 0 < μ k) (j : Fin n) :
    0 < seenMass x μ j := by
  unfold seenMass
  apply Finset.sum_pos (fun k _ => hμ k)
  exact ⟨j, by simp [seen]⟩

theorem order_preserved_arch {n : ℕ} (x μ : Fin n → ℝ) (hx : Monotone x) (hμ : ∀ k, 0 < μ k) :
    Monotone (wStep x μ) := by
  intro i j hij
  have hxij : x i ≤ x j := hx hij
  set A := seen x i
  set B := seen x j
  have memA : ∀ k, k ∈ A ↔ |x i - x k| ≤ 1 := by
    intro k; simp [A, seen]
  have memB : ∀ k, k ∈ B ↔ |x j - x k| ≤ 1 := by
    intro k; simp [B, seen]
  have hσA := seenMass_pos x μ hμ i
  have hσB := seenMass_pos x μ hμ j
  set g : Fin n → Fin n → ℝ := fun a b => μ a * μ b * (x b - x a)
  -- every pair outside C × C contributes a nonnegative amount
  have hpos : ∀ a ∈ A, ∀ b ∈ B, ¬ (a ∈ B ∧ b ∈ A) → 0 ≤ g a b := by
    intro a ha b hb hab
    have hab' : x a ≤ x b := by
      rw [memA] at ha; rw [memB] at hb
      rw [abs_le] at ha hb
      by_cases haB : a ∈ B
      · have hbA : b ∉ A := fun h => hab ⟨haB, h⟩
        rw [memA, abs_le] at hbA
        push Not at hbA
        by_cases h1 : -1 ≤ x i - x b
        · have := hbA h1; linarith
        · linarith
      · rw [memB, abs_le] at haB
        push Not at haB
        by_cases h1 : -1 ≤ x j - x a
        · have := haB h1; linarith
        · linarith
    exact mul_nonneg (mul_nonneg (hμ a).le (hμ b).le) (by linarith)
  set C := A ∩ B
  have hCC : ∑ p ∈ C ×ˢ C, g p.1 p.2 = 0 := by
    have hsym : ∑ p ∈ C ×ˢ C, g p.1 p.2 = ∑ p ∈ C ×ˢ C, g p.2 p.1 := by
      rw [Finset.sum_product, Finset.sum_product, Finset.sum_comm]
    have hneg : ∑ p ∈ C ×ˢ C, g p.2 p.1 = -∑ p ∈ C ×ˢ C, g p.1 p.2 := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl; intro p _; simp only [g]; ring
    linarith
  have hsub : C ×ˢ C ⊆ A ×ˢ B := by
    intro p hp
    simp only [C, Finset.mem_product, Finset.mem_inter] at hp ⊢
    exact ⟨hp.1.1, hp.2.2⟩
  have hge : 0 ≤ ∑ p ∈ A ×ˢ B, g p.1 p.2 := by
    rw [← hCC]
    apply Finset.sum_le_sum_of_subset_of_nonneg hsub
    intro p hp hpC
    simp only [Finset.mem_product] at hp
    apply hpos p.1 hp.1 p.2 hp.2
    rintro ⟨h1, h2⟩
    apply hpC
    simp only [C, Finset.mem_product, Finset.mem_inter]
    exact ⟨⟨hp.1, h1⟩, ⟨h2, hp.2⟩⟩
  have hexp : ∑ p ∈ A ×ˢ B, g p.1 p.2 =
      seenMass x μ i * (∑ b ∈ B, μ b * x b) - seenMass x μ j * (∑ a ∈ A, μ a * x a) := by
    rw [Finset.sum_product]
    simp only [g, seenMass]
    rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (s := B) (t := A),
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro a _
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl; intro b _
    ring
  unfold wStep
  rw [div_le_div_iff₀ hσA hσB]
  change (∑ k ∈ A, μ k * x k) * seenMass x μ j ≤ (∑ k ∈ B, μ k * x k) * seenMass x μ i
  linarith

end YeGoel2026



set_option linter.unreachableTactic false in
set_option linter.unusedTactic false in
set_option linter.unnecessarySeqFocus false in
open YeGoel2026 in
theorem solution {n : ℕ} (x μ : Fin n → ℝ) (hx : Monotone x) (hμ : ∀ k, 0 < μ k) :
    Monotone (wStep x μ) := by
  apply YeGoel2026.order_preserved_arch <;> assumption
