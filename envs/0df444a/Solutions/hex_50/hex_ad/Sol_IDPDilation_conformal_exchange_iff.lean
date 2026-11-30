-- Prove2me | solution 1 for IDPDilation.conformal_exchange_iff
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:42:53.873267+00:00
-- url     : https://prove2.me/submissions/e91ef77b-93c0-4a1f-9a11-853aab8e62bb

import Mathlib

lemma cex_uni (g : ℝ → ℝ) (hg : ConvexOn ℝ Set.univ g) (a b y : ℝ)
    (h1 : 0 ≤ y * (b - a)) (h2 : |y| ≤ |b - a|) :
    g (a + y) + g (b - y) ≤ g a + g b := by
  by_cases hab : b - a = 0
  · rw [hab, abs_zero] at h2
    have hy : y = 0 := abs_nonpos_iff.mp h2
    simp [hy]
  · set t := y / (b - a) with ht
    have hsq : 0 < (b - a) ^ 2 := by positivity
    have ht0 : 0 ≤ t := by
      have : t = y * (b - a) / (b - a) ^ 2 := by rw [ht]; field_simp
      rw [this]; positivity
    have ht1 : t ≤ 1 := by
      have habs : |t| ≤ 1 := by
        rw [ht, abs_div]
        exact div_le_one_of_le₀ h2 (abs_nonneg _)
      exact (abs_le.mp habs).2
    have hy : y = t * (b - a) := by rw [ht]; field_simp
    have e1 : a + y = (1 - t) • a + t • b := by
      simp only [smul_eq_mul]; rw [hy]; ring
    have e2 : b - y = t • a + (1 - t) • b := by
      simp only [smul_eq_mul]; rw [hy]; ring
    have c1 := hg.2 (Set.mem_univ a) (Set.mem_univ b) (by linarith : (0 : ℝ) ≤ 1 - t) ht0
      (by ring)
    have c2 := hg.2 (Set.mem_univ a) (Set.mem_univ b) ht0 (by linarith : (0 : ℝ) ≤ 1 - t)
      (by ring)
    rw [e1, e2]
    simp only [smul_eq_mul] at c1 c2 ⊢
    linarith

theorem solution {n : ℕ} (x₁ x₂ y : Fin n → ℝ) :
    (∀ f : Fin n → ℝ → ℝ, (∀ j, ConvexOn ℝ Set.univ (f j)) →
      ∑ j, (f j (x₁ j + y j) + f j (x₂ j - y j)) ≤ ∑ j, (f j (x₁ j) + f j (x₂ j))) ↔
    ∀ j, 0 ≤ y j * (x₂ j - x₁ j) ∧ |y j| ≤ |x₂ j - x₁ j| := by
  classical
  constructor
  · intro H j₀
    let f : Fin n → ℝ → ℝ := fun j u => if j = j₀ then u ^ 2 else 0
    have hf : ∀ j, ConvexOn ℝ Set.univ (f j) := by
      intro j
      by_cases hj : j = j₀
      · have : f j = fun u => u ^ 2 := by funext u; simp [f, hj]
        rw [this]; exact Even.convexOn_pow (by decide)
      · have : f j = fun _ => 0 := by funext u; simp [f, hj]
        rw [this]; exact convexOn_const 0 convex_univ
    have h := H f hf
    simp only [f] at h
    have hl : ∀ (p q : Fin n → ℝ), ∑ j, ((if j = j₀ then p j ^ 2 else 0) +
        (if j = j₀ then q j ^ 2 else 0)) = p j₀ ^ 2 + q j₀ ^ 2 := by
      intro p q
      rw [Finset.sum_add_distrib]
      simp
    have h' := h
    rw [show (∑ j, ((if j = j₀ then (x₁ j + y j) ^ 2 else 0) +
        (if j = j₀ then (x₂ j - y j) ^ 2 else 0))) = (x₁ j₀ + y j₀) ^ 2 + (x₂ j₀ - y j₀) ^ 2
        from hl (fun j => x₁ j + y j) (fun j => x₂ j - y j),
      hl x₁ x₂] at h'
    have key : y j₀ ^ 2 ≤ y j₀ * (x₂ j₀ - x₁ j₀) := by nlinarith
    refine ⟨by nlinarith [sq_nonneg (y j₀)], ?_⟩
    have hle : y j₀ * (x₂ j₀ - x₁ j₀) ≤ |y j₀| * |x₂ j₀ - x₁ j₀| := by
      rw [← abs_mul]; exact le_abs_self _
    have hsq : |y j₀| ^ 2 = y j₀ ^ 2 := sq_abs _
    by_contra hcon
    push Not at hcon
    have := abs_nonneg (x₂ j₀ - x₁ j₀)
    nlinarith
  · intro hc f hf
    apply Finset.sum_le_sum
    intro j _
    exact cex_uni (f j) (hf j) (x₁ j) (x₂ j) (y j) (hc j).1 (hc j).2
