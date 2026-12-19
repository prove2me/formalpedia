-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_follow_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T01:01:36.359818+00:00
-- url     : https://prove2.me/submissions/c736850b-7605-4980-8c9a-bc1128add707

import Mathlib
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret

namespace PriorAgnosticAgg

namespace Follow

lemma wavg_eq' (w₁ w₂ θ₁ θ₂ : ℝ) (h : w₁ + w₂ ≠ 0) :
    wavg w₁ w₂ θ₁ θ₂ = θ₁ + (θ₂ - θ₁) * (w₂ / (w₁ + w₂)) := by
  unfold wavg; field_simp; ring

/-- One profile, when expert 1's posterior is `p = l c / P₁`. -/
lemma prof (θ₁ θ₂ l a b c d : ℝ) (hl0 : 0 ≤ l) (hl1 : l ≤ 1) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hP1 : 0 < (1 - l) * a + l * c) :
    ((1 - l) * a * b + l * c * d) *
      (wavg ((1 - l) * a) (l * c) θ₁ θ₂ - wavg ((1 - l) * a * b) (l * c * d) θ₁ θ₂) ^ 2
      ≤ (θ₂ - θ₁) ^ 2 * (l * c * d * (1 - 2 * (l * c / ((1 - l) * a + l * c)))
          + ((1 - l) * a * b + l * c * d) * (l * c / ((1 - l) * a + l * c)) ^ 2) := by
  have hl1' : 0 ≤ 1 - l := by linarith
  rw [wavg_eq' _ _ _ _ (ne_of_gt hP1)]
  generalize hp : l * c / ((1 - l) * a + l * c) = p
  have hab := mul_nonneg (mul_nonneg hl1' ha) hb
  have hcd := mul_nonneg (mul_nonneg hl0 hc) hd
  rcases eq_or_lt_of_le (add_nonneg hab hcd) with hW | hW
  · have h2 : l * c * d = 0 := by linarith
    rw [← hW, h2]; simp
  rw [wavg_eq' _ _ _ _ (ne_of_gt hW)]
  generalize hWd : (1 - l) * a * b + l * c * d = W at hW ⊢
  have hqW : l * c * d / W * W = l * c * d := by field_simp
  generalize hq : l * c * d / W = q at hqW ⊢
  have hq0 : 0 ≤ q := by rw [← hq]; exact div_nonneg hcd hW.le
  have hq1 : q ≤ 1 := by rw [← hq, div_le_one hW]; linarith
  have e : W * (θ₁ + (θ₂ - θ₁) * p - (θ₁ + (θ₂ - θ₁) * q)) ^ 2
      = (θ₂ - θ₁) ^ 2 * (W * (p - q) ^ 2) := by ring
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have : W * (p - q) ^ 2 = q * W * q - 2 * (q * W) * p + W * p ^ 2 := by ring
  rw [this, hqW]
  have : l * c * d * q ≤ l * c * d := by nlinarith
  nlinarith

/-- **Following one expert.** -/
theorem binRegret_follow_le (θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) (hlam : lam ∈ Set.Icc (0:ℝ) 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1)
    (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fun x₁ _ => x₁) θ₁ θ₂ lam u₁ v₁ u₂ v₂ ≤ lam * (1 - lam) * (θ₂ - θ₁) ^ 2 := by
  obtain ⟨hl0, hl1⟩ := hlam
  obtain ⟨hu₁0, hu₁1⟩ := hu₁; obtain ⟨hv₁0, hv₁1⟩ := hv₁
  obtain ⟨hu₂0, hu₂1⟩ := hu₂; obtain ⟨hv₂0, hv₂1⟩ := hv₂
  have hl1' : 0 ≤ 1 - lam := by linarith
  -- contribution of one signal of expert 1
  have half : ∀ a c : ℝ, 0 ≤ a → 0 ≤ c →
      ((1 - lam) * a * u₂ + lam * c * v₂) *
        (wavg ((1 - lam) * a) (lam * c) θ₁ θ₂ - wavg ((1 - lam) * a * u₂) (lam * c * v₂) θ₁ θ₂) ^ 2
      + ((1 - lam) * a * (1 - u₂) + lam * c * (1 - v₂)) *
        (wavg ((1 - lam) * a) (lam * c) θ₁ θ₂
          - wavg ((1 - lam) * a * (1 - u₂)) (lam * c * (1 - v₂)) θ₁ θ₂) ^ 2
      ≤ lam * (1 - lam) * (θ₂ - θ₁) ^ 2 * (lam * a + (1 - lam) * c) := by
    intro a c ha hc
    rcases eq_or_lt_of_le (add_nonneg (mul_nonneg hl1' ha) (mul_nonneg hl0 hc)) with hP | hP
    · have h1 : (1 - lam) * a = 0 := by nlinarith [mul_nonneg hl1' ha, mul_nonneg hl0 hc]
      have h2 : lam * c = 0 := by linarith
      have e1 : (1 - lam) * a * u₂ + lam * c * v₂ = 0 := by rw [h1, h2]; ring
      have e2 : (1 - lam) * a * (1 - u₂) + lam * c * (1 - v₂) = 0 := by rw [h1, h2]; ring
      rw [e1, e2]; simp only [zero_mul, add_zero]; positivity
    have t1 := prof θ₁ θ₂ lam a u₂ c v₂ hl0 hl1 ha hu₂0 hc hv₂0 hP
    have t2 := prof θ₁ θ₂ lam a (1 - u₂) c (1 - v₂) hl0 hl1 ha (by linarith) hc (by linarith) hP
    refine le_trans (add_le_add t1 t2) ?_
    set P := (1 - lam) * a + lam * c with hPd
    have hpP : lam * c / P * P = lam * c := by field_simp
    have key : (θ₂ - θ₁) ^ 2 * (lam * c * v₂ * (1 - 2 * (lam * c / P))
          + ((1 - lam) * a * u₂ + lam * c * v₂) * (lam * c / P) ^ 2)
        + (θ₂ - θ₁) ^ 2 * (lam * c * (1 - v₂) * (1 - 2 * (lam * c / P))
          + ((1 - lam) * a * (1 - u₂) + lam * c * (1 - v₂)) * (lam * c / P) ^ 2)
        = (θ₂ - θ₁) ^ 2 * (lam * (1 - lam) * (a * c / P)) := by
      field_simp; ring
    rw [key]
    rw [show lam * (1 - lam) * (θ₂ - θ₁) ^ 2 * (lam * a + (1 - lam) * c)
      = (θ₂ - θ₁) ^ 2 * (lam * (1 - lam) * (lam * a + (1 - lam) * c)) by ring]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg hl0 hl1')
    rw [div_le_iff₀ hP]
    nlinarith [mul_nonneg (mul_nonneg hl0 hl1') (sq_nonneg (a - c))]
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  have h1 := half u₁ v₁ hu₁0 hv₁0
  have h2 := half (1 - u₁) (1 - v₁) (by linarith) (by linarith)
  have : lam * (1 - lam) * (θ₂ - θ₁) ^ 2 * (lam * u₁ + (1 - lam) * v₁)
      + lam * (1 - lam) * (θ₂ - θ₁) ^ 2 * (lam * (1 - u₁) + (1 - lam) * (1 - v₁))
      = lam * (1 - lam) * (θ₂ - θ₁) ^ 2 := by ring
  linarith

end Follow

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (θ₁ θ₂ lam u₁ v₁ u₂ v₂ : ℝ) (hlam : lam ∈ Set.Icc (0:ℝ) 1)
    (hu₁ : u₁ ∈ Set.Icc (0:ℝ) 1) (hv₁ : v₁ ∈ Set.Icc (0:ℝ) 1)
    (hu₂ : u₂ ∈ Set.Icc (0:ℝ) 1) (hv₂ : v₂ ∈ Set.Icc (0:ℝ) 1) :
    binRegret (fun x₁ _ => x₁) θ₁ θ₂ lam u₁ v₁ u₂ v₂ ≤ lam * (1 - lam) * (θ₂ - θ₁) ^ 2 :=
  PriorAgnosticAgg.Follow.binRegret_follow_le θ₁ θ₂ lam u₁ v₁ u₂ v₂ hlam hu₁ hv₁ hu₂ hv₂
