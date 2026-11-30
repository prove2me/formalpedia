-- Prove2me | solution 1 for FoundationsML.MultiClass.deepboost_symmetric_family_drops_nonnegativity_eq4
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T23:45:04.213659+00:00
-- url     : https://prove2.me/submissions/a9b2eaa1-099c-41b4-b3c7-9b960dae0aee

import Mathlib

open Finset in
theorem solution {X : Type*} {m N : ℕ} (Φ : ℝ → ℝ) (x : Fin m → X) (y : Fin m → ℝ)
    (h : Fin N → X → ℝ) (Λ : Fin N → ℝ) (hΛ : ∀ j, 0 ≤ Λ j) :
    let F : (Fin N → ℝ) → ℝ := fun α =>
      (1 / (m : ℝ)) * (∑ i, Φ (1 - y i * ∑ j, α j * h j (x i))) + ∑ j, Λ j * |α j|
    let G : (Fin N → ℝ) → (Fin N → ℝ) → ℝ := fun β γ =>
      (1 / (m : ℝ)) * (∑ i, Φ (1 - y i * (∑ j, β j * h j (x i) + ∑ j, γ j * (-h j (x i))))) +
        (∑ j, Λ j * β j + ∑ j, Λ j * γ j)
    (∀ α, G (fun j => max (α j) 0) (fun j => max (-α j) 0) = F α) ∧
    (∀ β γ : Fin N → ℝ, (∀ j, 0 ≤ β j) → (∀ j, 0 ≤ γ j) → F (β - γ) ≤ G β γ) ∧
    (∀ α, (∀ α', F α ≤ F α') ↔
      (∀ β γ : Fin N → ℝ, (∀ j, 0 ≤ β j) → (∀ j, 0 ≤ γ j) →
        G (fun j => max (α j) 0) (fun j => max (-α j) 0) ≤ G β γ)) ∧
    (∀ β γ : Fin N → ℝ, (∀ j, 0 ≤ β j) → (∀ j, 0 ≤ γ j) →
      (∀ β' γ' : Fin N → ℝ, (∀ j, 0 ≤ β' j) → (∀ j, 0 ≤ γ' j) → G β γ ≤ G β' γ') →
      ∀ α', F (β - γ) ≤ F α') := by
  intro F G
  -- the loss part depends only on β - γ
  have hloss : ∀ β γ : Fin N → ℝ, ∀ i, (∑ j, β j * h j (x i) + ∑ j, γ j * (-h j (x i))) =
      ∑ j, (β - γ) j * h j (x i) := by
    intro β γ i
    rw [← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [Pi.sub_apply]; ring
  have hG : ∀ β γ : Fin N → ℝ, G β γ = (1 / (m : ℝ)) * (∑ i, Φ (1 - y i * ∑ j, (β - γ) j * h j (x i))) +
      (∑ j, Λ j * β j + ∑ j, Λ j * γ j) := by
    intro β γ
    simp only [G, hloss]
  have h1 : ∀ α, G (fun j => max (α j) 0) (fun j => max (-α j) 0) = F α := by
    intro α
    rw [hG]
    have hd : ((fun j => max (α j) 0) - fun j => max (-α j) 0) = α := by
      funext j; simp only [Pi.sub_apply]
      rcases le_total 0 (α j) with hj | hj
      · rw [max_eq_left hj, max_eq_right (by linarith)]; ring
      · rw [max_eq_right hj, max_eq_left (by linarith)]; ring
    rw [hd, ← sum_add_distrib]
    simp only [F]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [← mul_add]
    congr 1
    rcases le_total 0 (α j) with hj | hj
    · rw [max_eq_left hj, max_eq_right (by linarith), abs_of_nonneg hj]; ring
    · rw [max_eq_right hj, max_eq_left (by linarith), abs_of_nonpos hj]; ring
  have h2 : ∀ β γ : Fin N → ℝ, (∀ j, 0 ≤ β j) → (∀ j, 0 ≤ γ j) → F (β - γ) ≤ G β γ := by
    intro β γ hβ hγ
    rw [hG]
    simp only [F]
    apply add_le_add le_rfl
    rw [← sum_add_distrib]
    refine sum_le_sum fun j _ => ?_
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (hΛ j)
    simp only [Pi.sub_apply]
    rw [abs_le]; constructor <;> linarith [hβ j, hγ j]
  have hpos : ∀ α : Fin N → ℝ, ∀ j, 0 ≤ (fun j => max (α j) 0) j := fun α j => le_max_right _ _
  have hneg : ∀ α : Fin N → ℝ, ∀ j, 0 ≤ (fun j => max (-α j) 0) j := fun α j => le_max_right _ _
  refine ⟨h1, h2, ?_, ?_⟩
  · intro α
    constructor
    · intro hmin β γ hβ hγ
      rw [h1]; exact (hmin _).trans (h2 β γ hβ hγ)
    · intro hmin α'
      have := hmin _ _ (hpos α') (hneg α')
      rwa [h1, h1] at this
  · intro β γ hβ hγ hmin α'
    have := hmin _ _ (hpos α') (hneg α')
    rw [h1] at this
    exact (h2 β γ hβ hγ).trans this
