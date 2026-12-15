-- Prove2me | solution 1 for sudoku16_xor_weight55_unique_two_cell_test_for_switch_family
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-14T23:50:28.252917+00:00
-- url     : https://prove2.me/submissions/e6e05ecd-004b-47a4-ac97-cb8dc636f32a

import Definitions.hex_33.hex_89.Def_sudoku16_xor_weight55_eight_cell_switch_family

set_option maxHeartbeats 0
set_option maxRecDepth 16384
set_option Elab.async false
set_option exponentiation.threshold 2048
open Weight55Exterior Weight55Switch

private def pos (j : Fin 7) : Fin 397 := ([227,272,282,260,247,223,205] : List (Fin 397))[j.val]!
private def leftRow (j : Fin 3) : Fin 397 := ([226,295,217] : List (Fin 397))[j.val]!
private def rightRow (j : Fin 3) : Fin 397 := ([255,290,200] : List (Fin 397))[j.val]!
private abbrev okAt (x : Fin 256) (b : Bool) := ∀ j : Fin 7, layout (pos j) x.val = b
private theorem yesRows : ∀ j : Fin 7, ∀ i : Fin 8, layout (pos j) (seed i.val) = true := by decide +kernel
private theorem noLeft : ∀ j : Fin 3, ¬ (∀ i : Fin 8, layout (leftRow j) (seed i.val) = true) := by decide +kernel
private theorem noRight : ∀ j : Fin 3, ¬ (∀ i : Fin 8, layout (rightRow j) (seed i.val) = true) := by decide +kernel
private theorem sides : ∀ (x : Fin 256) (b : Bool), okAt x b →
    (∀ j : Fin 3, layout (leftRow j) x.val = b) ∨ (∀ j : Fin 3, layout (rightRow j) x.val = b) := by decide +kernel
private theorem forceL : ∀ (x : Fin 256) (b : Bool), okAt x b →
    (∀ j : Fin 3, layout (leftRow j) x.val ≠ b) → x=61 ∧ b=true := by decide +kernel
private theorem forceR : ∀ (x : Fin 256) (b : Bool), okAt x b →
    (∀ j : Fin 3, layout (rightRow j) x.val ≠ b) → x=126 ∧ b=true := by decide +kernel
private theorem allowsL : ∀ j : Fin 3, layout (leftRow j) 126 = true := by decide +kernel
private theorem allowsR : ∀ j : Fin 3, layout (rightRow j) 61 = true := by decide +kernel
private theorem gate : ∀ t : Fin 397, (∀ i : Fin 8, layout t (seed i.val) = true) ↔
    layout t 61 = true ∧ layout t 126 = true := by decide +kernel
theorem solution : ∀ (x y : Fin 256) (b c : Bool),
    (∀ t : Fin 397, Weight55Switch.Anchored (Weight55Exterior.layout t) ↔
       Weight55Exterior.layout t x.val = b ∧ Weight55Exterior.layout t y.val = c) ↔
    (x = 61 ∧ y = 126 ∧ b = true ∧ c = true) ∨ (x = 126 ∧ y = 61 ∧ b = true ∧ c = true) := by
  intro x y b c
  constructor
  · intro h
    have hx : okAt x b := fun j => ((h _).mp (yesRows j)).1
    have hy : okAt y c := fun j => ((h _).mp (yesRows j)).2
    rcases sides x b hx with left | right
    · obtain ⟨rfl,rfl⟩ := forceL y c hy fun j e => noLeft j ((h _).mpr ⟨left j,e⟩)
      obtain ⟨rfl,rfl⟩ := forceR x b hx fun j e => noRight j ((h _).mpr ⟨e,allowsR j⟩)
      exact Or.inr ⟨rfl,rfl,rfl,rfl⟩
    · obtain ⟨rfl,rfl⟩ := forceR y c hy fun j e => noRight j ((h _).mpr ⟨right j,e⟩)
      obtain ⟨rfl,rfl⟩ := forceL x b hx fun j e => noLeft j ((h _).mpr ⟨e,allowsL j⟩)
      exact Or.inl ⟨rfl,rfl,rfl,rfl⟩
  · rintro (⟨rfl,rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl,rfl⟩)
    · exact gate
    · intro t
      exact (gate t).trans and_comm
