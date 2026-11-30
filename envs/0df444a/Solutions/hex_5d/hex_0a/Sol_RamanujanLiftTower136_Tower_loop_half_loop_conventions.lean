-- Prove2me | solution 1 for RamanujanLiftTower136.Tower.loop_half_loop_conventions
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:15:45.596826+00:00
-- url     : https://prove2.me/submissions/50cbb0ba-25fa-4e12-9f4a-1c9828ffd2a5

import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Group.Nat.Even
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Order.Fin.Basic
import Mathlib.Tactic.Linarith

namespace RamanujanLiftTower136.Tower.HL136

theorem loop_reverse {V : Type} {d : ℕ} (f : Fin d → Equiv.Perm V) (r : Fin d → Fin d)
    (hf : ∀ j, f (r j) = (f j)⁻¹) (t : V) (j : Fin d) (h : f j t = t) : f (r j) t = t := by
  rw [hf j, Equiv.Perm.inv_eq_iff_eq]; exact h.symm

theorem pair_loops_even {V : Type} [DecidableEq V] {d : ℕ} (f : Fin d → Equiv.Perm V) (r : Fin d → Fin d)
    (hr : Function.Involutive r) (hf : ∀ j, f (r j) = (f j)⁻¹) (t : V) :
    Even (Finset.univ.filter (fun j => f j t = t ∧ r j ≠ j)).card := by
  set S := Finset.univ.filter (fun j => f j t = t ∧ r j ≠ j) with hS
  have hsplit := Finset.card_filter_add_card_filter_not (s := S) (fun j => j < r j)
  have hAB : (S.filter (fun j => j < r j)).card = (S.filter (fun j => ¬ j < r j)).card := by
    apply Finset.card_bij' (fun j _ => r j) (fun j _ => r j)
    · intro a ha
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      refine ⟨⟨loop_reverse f r hf t a ha.1.1, ?_⟩, ?_⟩
      · rw [hr a]; exact fun h => ha.1.2 h.symm
      · rw [hr a]; exact not_lt.mpr ha.2.le
    · intro a ha
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
      have hlt : r a < a := lt_of_le_of_ne (not_lt.mp ha.2) ha.1.2
      refine ⟨⟨loop_reverse f r hf t a ha.1.1, ?_⟩, ?_⟩
      · rw [hr a]; exact fun h => ha.1.2 h.symm
      · rw [hr a]; exact hlt
    · intro a _; exact hr a
    · intro a _; exact hr a
  exact ⟨(S.filter (fun j => j < r j)).card, by omega⟩

theorem diag_split {V : Type} [DecidableEq V] {d : ℕ} (f : Fin d → Equiv.Perm V) (r : Fin d → Fin d) (t : V) :
    (Finset.univ.filter (fun j => f j t = t)).card =
      (Finset.univ.filter (fun j => f j t = t ∧ r j = j)).card +
      (Finset.univ.filter (fun j => f j t = t ∧ r j ≠ j)).card := by
  rw [← Finset.card_filter_add_card_filter_not (s := Finset.univ.filter (fun j => f j t = t))
    (fun j => r j = j)]
  simp only [Finset.filter_filter]

theorem lifted_half_loop {V : Type} {d : ℕ} (f : Fin d → Equiv.Perm V) (β : V → Fin d → Bool)
    (t : V) (j : Fin d) (h : f j t = t) :
    (β t j = false → ∀ b : Bool, (f j t, xor b (β t j)) = (t, b)) ∧
    (β t j = true → ∀ b : Bool, (f j t, xor b (β t j)) = (t, !b)) := by
  refine ⟨fun hb b => ?_, fun hb b => ?_⟩ <;> simp [h, hb]

end RamanujanLiftTower136.Tower.HL136

theorem solution :
    ∀ {V : Type} [DecidableEq V] {d : ℕ} (f : Fin d → Equiv.Perm V) (r : Fin d → Fin d),
      Function.Involutive r → (∀ j, f (r j) = (f j)⁻¹) → ∀ t : V,
      (∀ j, f j t = t → f (r j) t = t) ∧
      (Finset.univ.filter (fun j => f j t = t)).card =
        (Finset.univ.filter (fun j => f j t = t ∧ r j = j)).card +
        (Finset.univ.filter (fun j => f j t = t ∧ r j ≠ j)).card ∧
      Even (Finset.univ.filter (fun j => f j t = t ∧ r j ≠ j)).card ∧
      (∀ (β : V → Fin d → Bool) (j : Fin d), f j t = t →
        (β t j = false → ∀ b : Bool, (f j t, xor b (β t j)) = (t, b)) ∧
        (β t j = true → ∀ b : Bool, (f j t, xor b (β t j)) = (t, !b))) := by
  intro V _ d f r hr hf t
  exact ⟨fun j h => RamanujanLiftTower136.Tower.HL136.loop_reverse f r hf t j h,
    RamanujanLiftTower136.Tower.HL136.diag_split f r t,
    RamanujanLiftTower136.Tower.HL136.pair_loops_even f r hr hf t,
    fun β j h => RamanujanLiftTower136.Tower.HL136.lifted_half_loop f β t j h⟩
