-- Prove2me | solution 1 for ChoresWMMS.lemma_4_green_terms
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:58:30.210238+00:00
-- url     : https://prove2.me/submissions/8d008f46-822c-4f77-a5a0-335b881a1d02

import Mathlib

open Finset

theorem solution (w₁ w₂ a b c d : ℝ) (hw₂ : 0 < w₂) (hw : w₂ ≤ w₁) :
    let r : Fin 8 → ℝ := ![
      max (w₁ / w₁) (((1 - b) * w₁ + c * w₂) / w₂),
      max ((a * w₁ + d * w₂) / w₁) (w₂ / w₂),
      max ((a * w₁ + (1 - d) * w₂) / w₁) (((1 - b) * w₁ + (1 - c) * w₂) / w₂),
      max (((1 - a) * w₁ + d * w₂) / w₁) ((b * w₁ + c * w₂) / w₂),
      max (((1 - a) * w₁ + (1 - d) * w₂) / w₁) (w₁ / w₂),
      max (w₂ / w₁) ((b * w₁ + (1 - c) * w₂) / w₂),
      max ((w₁ + (1 - d) * w₂) / w₁) ((1 - b) * w₁ / w₂),
      max (((1 - a) * w₁ + w₂) / w₁) (b * w₁ / w₂)]
    let κ : Fin 8 → ℝ := ![
      (1 - b) * w₁ / w₂ + c,
      a + d * w₂ / w₁,
      max (a + (1 - d) * w₂ / w₁) (1 - c + (1 - b) * w₁ / w₂),
      max (1 - a + d * w₂ / w₁) (b * w₁ / w₂ + c),
      max ((1 - a) + (1 - d) * w₂ / w₁) (w₁ / w₂),
      b * w₁ / w₂ + 1 - c,
      max (1 + (1 - d) * w₂ / w₁) ((1 - b) * w₁ / w₂),
      max (1 - a + w₂ / w₁) (b * w₁ / w₂)]
    (∀ k, κ k ≤ r k) ∧ (∀ k, r k ≤ max 1 (κ k)) ∧
      univ.inf' univ_nonempty κ ≤ univ.inf' univ_nonempty r ∧
      univ.inf' univ_nonempty r ≤ max 1 (univ.inf' univ_nonempty κ) := by
  intro r κ
  have hw₁ : 0 < w₁ := lt_of_lt_of_le hw₂ hw
  have e1 : ∀ p q : ℝ, (p * w₁ + q * w₂) / w₁ = p + q * w₂ / w₁ := by
    intro p q; field_simp
  have e2 : ∀ p q : ℝ, (p * w₁ + q * w₂) / w₂ = p * w₁ / w₂ + q := by
    intro p q; field_simp
  have s1 : w₁ / w₁ = 1 := div_self hw₁.ne'
  have s2 : w₂ / w₂ = 1 := div_self hw₂.ne'
  have s3 : w₂ / w₁ ≤ 1 := (div_le_one hw₁).mpr hw
  have e3 : (w₁ + (1 - d) * w₂) / w₁ = 1 + (1 - d) * w₂ / w₁ := by field_simp
  have e4 : ((1 - a) * w₁ + w₂) / w₁ = 1 - a + w₂ / w₁ := by field_simp
  have e5 : (1 - b) * w₁ / w₂ + (1 - c) = 1 - c + (1 - b) * w₁ / w₂ := by ring
  have e6 : b * w₁ / w₂ + (1 - c) = b * w₁ / w₂ + 1 - c := by ring
  have hr : ∀ k, κ k ≤ r k ∧ r k ≤ max 1 (κ k) := by
    intro k
    fin_cases k <;> simp only [r, κ, Fin.reduceFinMk, Matrix.cons_val, Matrix.cons_val_zero,
      Matrix.cons_val_one, Fin.isValue] <;> simp only [e1, e2, e3, e4, s1, s2, e5, e6]
    all_goals first
      | exact ⟨le_max_right _ _, le_rfl⟩
      | exact ⟨le_max_left _ _, (max_comm _ _).le⟩
      | exact ⟨le_rfl, le_max_right _ _⟩
      | exact ⟨le_max_right _ _, max_le_max s3 le_rfl⟩
  obtain ⟨k0, _, hk0⟩ := Finset.exists_mem_eq_inf' univ_nonempty κ
  refine ⟨fun k => (hr k).1, fun k => (hr k).2, ?_, ?_⟩
  · exact Finset.le_inf' _ _ fun k _ => (Finset.inf'_le _ (mem_univ k)).trans (hr k).1
  · rw [hk0]
    exact (Finset.inf'_le _ (mem_univ k0)).trans (hr k0).2
