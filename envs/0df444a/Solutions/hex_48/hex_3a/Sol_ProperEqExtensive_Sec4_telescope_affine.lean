-- Prove2me | solution 1 for ProperEqExtensive.Sec4.telescope_affine
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:41:53.48613+00:00
-- url     : https://prove2.me/submissions/08946608-6d01-45e4-b8e4-71e8bdad62d2

import Mathlib

namespace ProperEqExtensive.Sec4

theorem telescope_affine' {E : Type} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (K : ℕ) (y p q : ℕ → E) (hstep : ∀ t < K, y (t + 1) = y t + p t - q t)
    (B : Finset E) (hyK : y K ∈ B) (hp : ∀ t < K, p t ∈ B) (hq : ∀ t < K, q t ∈ B) :
    y 0 = ∑ b ∈ B, ((if b = y K then (1 : ℝ) else 0) +
        ((Finset.range K).filter (fun t => q t = b)).card -
        ((Finset.range K).filter (fun t => p t = b)).card) • b ∧
      ∑ b ∈ B, ((if b = y K then (1 : ℝ) else 0) +
        ((Finset.range K).filter (fun t => q t = b)).card -
        ((Finset.range K).filter (fun t => p t = b)).card) = 1 ∧
      ∀ b, |(if b = y K then (1 : ℝ) else 0) +
        ((Finset.range K).filter (fun t => q t = b)).card -
        ((Finset.range K).filter (fun t => p t = b)).card| ≤ K + 1 := by
  -- telescoping: y 0 = y K + Σ (q t - p t)
  have htel : ∀ n ≤ K, y 0 = y n + ∑ t ∈ Finset.range n, (q t - p t) := by
    intro n hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [ih (by omega), Finset.sum_range_succ, hstep n (by omega)]
      abel
  -- fiberwise counting
  have hfib : ∀ f : ℕ → E, (∀ t < K, f t ∈ B) →
      ∑ t ∈ Finset.range K, f t =
        ∑ b ∈ B, (((Finset.range K).filter (fun t => f t = b)).card : ℝ) • b := by
    intro f hf
    rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.range K) (t := B) (g := f)
      (fun t ht => hf t (Finset.mem_range.mp ht))]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_congr rfl (fun t ht => (Finset.mem_filter.mp ht).2), Finset.sum_const,
      Nat.cast_smul_eq_nsmul]
  have hfibc : ∀ f : ℕ → E, (∀ t < K, f t ∈ B) →
      ∑ b ∈ B, (((Finset.range K).filter (fun t => f t = b)).card : ℝ) = K := by
    intro f hf
    have := Finset.card_eq_sum_card_fiberwise (s := Finset.range K) (t := B) (f := f)
      (fun t ht => hf t (Finset.mem_range.mp ht))
    rw [Finset.card_range] at this
    exact_mod_cast this.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [htel K le_rfl, Finset.sum_sub_distrib, hfib q hq, hfib p hp]
    simp only [sub_smul, add_smul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ite_smul,
      one_smul, zero_smul, Finset.sum_ite_eq', hyK, if_true]
    abel
  · rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hfibc q hq, hfibc p hp]
    simp [Finset.sum_ite_eq', hyK]
  · intro b
    have h1 : (((Finset.range K).filter (fun t => q t = b)).card : ℝ) ≤ K := by
      have := Finset.card_filter_le (Finset.range K) (fun t => q t = b)
      rw [Finset.card_range] at this; exact_mod_cast this
    have h2 : (((Finset.range K).filter (fun t => p t = b)).card : ℝ) ≤ K := by
      have := Finset.card_filter_le (Finset.range K) (fun t => p t = b)
      rw [Finset.card_range] at this; exact_mod_cast this
    have h3 : (0 : ℝ) ≤ ((Finset.range K).filter (fun t => q t = b)).card := Nat.cast_nonneg _
    have h4 : (0 : ℝ) ≤ ((Finset.range K).filter (fun t => p t = b)).card := Nat.cast_nonneg _
    rw [abs_le]
    split_ifs <;> constructor <;> linarith

end ProperEqExtensive.Sec4

theorem solution {E : Type} [AddCommGroup E] [Module ℝ E] [DecidableEq E]
    (K : ℕ) (y p q : ℕ → E) (hstep : ∀ t < K, y (t + 1) = y t + p t - q t)
    (B : Finset E) (hyK : y K ∈ B) (hp : ∀ t < K, p t ∈ B) (hq : ∀ t < K, q t ∈ B) :
    y 0 = ∑ b ∈ B, ((if b = y K then (1 : ℝ) else 0) +
        ((Finset.range K).filter (fun t => q t = b)).card -
        ((Finset.range K).filter (fun t => p t = b)).card) • b ∧
      ∑ b ∈ B, ((if b = y K then (1 : ℝ) else 0) +
        ((Finset.range K).filter (fun t => q t = b)).card -
        ((Finset.range K).filter (fun t => p t = b)).card) = 1 ∧
      ∀ b, |(if b = y K then (1 : ℝ) else 0) +
        ((Finset.range K).filter (fun t => q t = b)).card -
        ((Finset.range K).filter (fun t => p t = b)).card| ≤ K + 1 :=
  ProperEqExtensive.Sec4.telescope_affine' K y p q hstep B hyK hp hq
