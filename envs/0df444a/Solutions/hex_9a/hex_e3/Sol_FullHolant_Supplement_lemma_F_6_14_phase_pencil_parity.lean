-- Prove2me | solution 1 for FullHolant.Supplement.lemma_F_6_14_phase_pencil_parity
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:04:19.170141+00:00
-- url     : https://prove2.me/submissions/d3df0a25-ff52-4790-b929-3ced585686bc

import Mathlib

set_option autoImplicit false

theorem solution {Y : Type} (par : Y → Bool) (A B : Y → ℂ) (s : Fin 3 → ℂ)
    (hs : Function.Injective s)
    (h : ∀ i, (∀ y, par y = true → A y - s i * B y = 0) ∨
      (∀ y, par y = false → A y - s i * B y = 0)) :
    (∀ y, par y = true → A y = 0 ∧ B y = 0) ∨ (∀ y, par y = false → A y = 0 ∧ B y = 0) := by
  classical
  let c : Fin 3 → Bool := fun i => decide (∀ y, par y = true → A y - s i * B y = 0)
  obtain ⟨i, j, hij, hc⟩ := Fintype.exists_ne_map_eq_of_card_lt c (by simp)
  have hsij : s i - s j ≠ 0 := sub_ne_zero.mpr (fun e => hij (hs e))
  have key : ∀ (b : Bool), (∀ y, par y = b → A y - s i * B y = 0) →
      (∀ y, par y = b → A y - s j * B y = 0) → ∀ y, par y = b → A y = 0 ∧ B y = 0 := by
    intro b hi hj y hy
    have e1 := hi y hy
    have e2 := hj y hy
    have hB : B y = 0 := by
      have : (s i - s j) * B y = 0 := by linear_combination e2 - e1
      exact (mul_eq_zero.mp this).resolve_left hsij
    refine ⟨?_, hB⟩
    rw [hB, mul_zero, sub_zero] at e1
    exact e1
  by_cases hci : c i = true
  · have hcj : c j = true := hc ▸ hci
    simp only [c, decide_eq_true_eq] at hci hcj
    exact Or.inl (key true hci hcj)
  · have hcj : ¬ c j = true := hc ▸ hci
    simp only [c, decide_eq_true_eq] at hci hcj
    exact Or.inr (key false ((h i).resolve_left hci) ((h j).resolve_left hcj))
