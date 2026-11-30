-- Prove2me | solution 1 for RecoveryStorage3SUM.Tradeoff.collision_formula_general
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T12:41:44.867138+00:00
-- url     : https://prove2.me/submissions/8d789ec5-b410-4626-af54-31aa062105ea

import Mathlib
set_option autoImplicit false
theorem solution {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (f : α → β) :
    ((Finset.univ.filter (fun x : α × α => f x.1 = f x.2)).card : ℝ) /
        (Fintype.card α : ℝ) ^ 2 =
      ∑ r : β, (((Finset.univ.filter (fun x => f x = r)).card : ℝ) / Fintype.card α) ^ 2 := by
  have hcard : (Finset.univ.filter (fun x : α × α => f x.1 = f x.2)).card
      = ∑ r : β, (Finset.univ.filter (fun x => f x = r)).card ^ 2 := by
    rw [Finset.card_eq_sum_card_fiberwise (f := fun x : α × α => f x.1)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
    apply Finset.sum_congr rfl
    intro r _
    have : (Finset.univ.filter (fun x : α × α => f x.1 = f x.2)).filter (fun x => f x.1 = r) =
        (Finset.univ.filter (fun x => f x = r)) ×ˢ (Finset.univ.filter (fun x => f x = r)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h2, h1 ▸ h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1.trans h2.symm, h1⟩
    rw [this, Finset.card_product, sq]
  rw [hcard]
  push_cast
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro r _
  rw [div_pow]
