-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_avg_half_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:40:46.880295+00:00
-- url     : https://prove2.me/submissions/19184bb3-c622-4daf-b3d7-f55770d6cfbf

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg

namespace AvgHalf

lemma wavg_eq (w₁ w₂ θ₁ θ₂ : ℝ) (h : w₁ + w₂ ≠ 0) :
    wavg w₁ w₂ θ₁ θ₂ = θ₁ + (θ₂ - θ₁) * (w₂ / (w₁ + w₂)) := by
  unfold wavg; field_simp; ring

lemma core (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (hac : 0 < a + c) (hbd : 0 < b + d) (hP : 0 < a * b + c * d) :
    (a * b + c * d) / 2 * ((c / (a + c) + d / (b + d)) / 2 - c * d / (a * b + c * d)) ^ 2
      ≤ (a * d + b * c) / 32 := by
  have h1' : a + c ≠ 0 := hac.ne'
  have h2' : b + d ≠ 0 := hbd.ne'
  have h3' : a * b + c * d ≠ 0 := hP.ne'
  have h4' : a * b + d * c ≠ 0 := by rw [mul_comm d c]; exact h3'
  have hE : (c / (a + c) + d / (b + d)) / 2 - c * d / (a * b + c * d)
      = (a * b - c * d) * (a * d + b * c) / (2 * (a + c) * (b + d) * (a * b + c * d)) := by
    field_simp; ring
  rw [hE]
  have key : (a * d + b * c) / 32 - (a * b + c * d) / 2 *
      ((a * b - c * d) * (a * d + b * c) / (2 * (a + c) * (b + d) * (a * b + c * d))) ^ 2
      = (a * d + b * c) * ((a * b + c * d) * ((a - c) * (b - d)) ^ 2 + 16 * a * b * c * d * (a * d + b * c))
        / (32 * (a + c) ^ 2 * (b + d) ^ 2 * (a * b + c * d)) := by
    rw [div_pow, eq_div_iff (by positivity)]
    field_simp
    ring
  have hQ : 0 ≤ (a * d + b * c) * ((a * b + c * d) * ((a - c) * (b - d)) ^ 2 + 16 * a * b * c * d * (a * d + b * c))
        / (32 * (a + c) ^ 2 * (b + d) ^ 2 * (a * b + c * d)) := by
    apply div_nonneg _ (by positivity)
    have h1 : 0 ≤ a * d + b * c := by positivity
    have h2 : 0 ≤ a * b + c * d := by positivity
    have h3 : 0 ≤ a * b * c * d := by positivity
    have : 0 ≤ (a * b + c * d) * ((a - c) * (b - d)) ^ 2 + 16 * a * b * c * d * (a * d + b * c) := by
      have := mul_nonneg h3 h1
      have := mul_nonneg h2 (sq_nonneg ((a - c) * (b - d)))
      nlinarith
    exact mul_nonneg h1 this
  linarith

lemma prof (θ₁ θ₂ a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    ((1 - 1/2) * a * b + 1/2 * c * d) *
      ((wavg ((1 - 1/2) * a) (1/2 * c) θ₁ θ₂ + wavg ((1 - 1/2) * b) (1/2 * d) θ₁ θ₂) / 2
        - wavg ((1 - 1/2) * a * b) (1/2 * c * d) θ₁ θ₂) ^ 2
      ≤ (θ₂ - θ₁) ^ 2 * ((a * d + b * c) / 32) := by
  have hR : 0 ≤ (θ₂ - θ₁) ^ 2 * ((a * d + b * c) / 32) := by positivity
  rcases eq_or_lt_of_le (add_nonneg ha hc) with hac | hac
  · have ha0 : a = 0 := by linarith
    have hc0 : c = 0 := by linarith
    subst ha0 hc0; simp
  rcases eq_or_lt_of_le (add_nonneg hb hd) with hbd | hbd
  · have hb0 : b = 0 := by linarith
    have hd0 : d = 0 := by linarith
    subst hb0 hd0; simp
  rcases eq_or_lt_of_le (add_nonneg (mul_nonneg ha hb) (mul_nonneg hc hd)) with hP | hP
  · have : (1 - 1/2) * a * b + 1/2 * c * d = 0 := by linarith
    rw [this, zero_mul]; exact hR
  rw [wavg_eq _ _ _ _ (by linarith), wavg_eq _ _ _ _ (by linarith), wavg_eq _ _ _ _ (by linarith)]
  have e1 : 1/2 * c / ((1 - 1/2) * a + 1/2 * c) = c / (a + c) := by
    rw [div_eq_div_iff (ne_of_gt (by linarith)) (ne_of_gt hac)]; ring
  have e2 : 1/2 * d / ((1 - 1/2) * b + 1/2 * d) = d / (b + d) := by
    rw [div_eq_div_iff (ne_of_gt (by linarith)) (ne_of_gt hbd)]; ring
  have e3 : 1/2 * c * d / ((1 - 1/2) * a * b + 1/2 * c * d) = c * d / (a * b + c * d) := by
    rw [div_eq_div_iff (ne_of_gt (by linarith)) (ne_of_gt hP)]; ring
  rw [e1, e2, e3]
  have h := core a b c d ha hb hc hd hac hbd hP
  have eq : ((1 - 1/2) * a * b + 1/2 * c * d) *
      ((θ₁ + (θ₂ - θ₁) * (c / (a + c)) + (θ₁ + (θ₂ - θ₁) * (d / (b + d)))) / 2
        - (θ₁ + (θ₂ - θ₁) * (c * d / (a * b + c * d)))) ^ 2
      = (θ₂ - θ₁) ^ 2 * ((a * b + c * d) / 2 * ((c / (a + c) + d / (b + d)) / 2 - c * d / (a * b + c * d)) ^ 2) := by
    ring
  rw [eq]
  exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

/-- Simple averaging has regret at most `(θ₂ - θ₁)² / 16` on every conditionally independent
binary-signal structure with uniform prior. -/
theorem binRegret_avg_half_le (θ₁ θ₂ u₁ v₁ u₂ v₂ : ℝ)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1)
    (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fun x₁ x₂ => (x₁ + x₂) / 2) θ₁ θ₂ (1/2) u₁ v₁ u₂ v₂ ≤ (θ₂ - θ₁) ^ 2 / 16 := by
  obtain ⟨hu₁0, hu₁1⟩ := hu₁; obtain ⟨hv₁0, hv₁1⟩ := hv₁
  obtain ⟨hu₂0, hu₂1⟩ := hu₂; obtain ⟨hv₂0, hv₂1⟩ := hv₂
  have hl : ∀ (w : ℝ) (s : Bool), 0 ≤ w → w ≤ 1 → 0 ≤ lik w s := by
    intro w s h0 h1; cases s <;> simp [lik] <;> linarith
  unfold binRegret
  simp only [Fintype.sum_bool]
  have t := fun s₁ s₂ => prof θ₁ θ₂ (lik u₁ s₁) (lik u₂ s₂) (lik v₁ s₁) (lik v₂ s₂)
    (hl _ _ hu₁0 hu₁1) (hl _ _ hu₂0 hu₂1) (hl _ _ hv₁0 hv₁1) (hl _ _ hv₂0 hv₂1)
  have tTT := t true true
  have tTF := t true false
  have tFT := t false true
  have tFF := t false false
  have hsum : (θ₂ - θ₁) ^ 2 * ((lik u₁ true * lik v₂ true + lik u₂ true * lik v₁ true) / 32)
      + (θ₂ - θ₁) ^ 2 * ((lik u₁ true * lik v₂ false + lik u₂ false * lik v₁ true) / 32)
      + ((θ₂ - θ₁) ^ 2 * ((lik u₁ false * lik v₂ true + lik u₂ true * lik v₁ false) / 32)
      + (θ₂ - θ₁) ^ 2 * ((lik u₁ false * lik v₂ false + lik u₂ false * lik v₁ false) / 32))
      = (θ₂ - θ₁) ^ 2 / 16 := by
    simp only [lik, if_true, Bool.false_eq_true, if_false]; ring
  refine le_trans (add_le_add (add_le_add tTT tTF) (add_le_add tFT tFF)) ?_
  linarith [hsum]

end AvgHalf

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (θ₁ θ₂ u₁ v₁ u₂ v₂ : ℝ)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1)
    (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fun x₁ x₂ => (x₁ + x₂) / 2) θ₁ θ₂ (1/2) u₁ v₁ u₂ v₂ ≤ (θ₂ - θ₁) ^ 2 / 16 :=
  PriorAgnosticAgg.AvgHalf.binRegret_avg_half_le θ₁ θ₂ u₁ v₁ u₂ v₂ hu₁ hv₁ hu₂ hv₂
