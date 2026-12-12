-- Prove2me | solution 1 for DegenerateFlexibleColoring.T10_pigeonhole_clique_impossibility
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:48:27.605627+00:00
-- url     : https://prove2.me/submissions/cd438a6c-6a22-4b39-a3fe-6c802730653e

import Definitions.hex_27.hex_d0.Def_DegenerateFlexibleColoringCert_90NT7R

open DegenerateFlexibleColoring

theorem solution :
    ∀ (m : Nat) (f : Fin (m + 1) → Fin m),
      ∃ x y : Fin (m + 1), x ≠ y ∧ f x = f y := by
  intro m
  induction m with
  | zero =>
    intro f
    exact Fin.elim0 (f ⟨0, Nat.zero_lt_succ 0⟩)
  | succ k ih =>
    intro f
    -- Check if any x < k+1 has f x = f (last)
    let last : Fin (k + 2) := ⟨k + 1, Nat.lt_succ_self _⟩
    by_cases hhit : ∃ x : Fin (k + 1), f ⟨x.val, by omega⟩ = f last
    · rcases hhit with ⟨x, hx⟩
      refine ⟨⟨x.val, by omega⟩, last, ?_, hx⟩
      intro heq
      have hv : x.val = k + 1 := congrArg Fin.val heq
      omega
    · -- No x < k+1 hits f last, so we can compress Fin (k+1) -> Fin k!
      have hne : ∀ x : Fin (k + 1), (f ⟨x.val, by omega⟩).val ≠ (f last).val := by
        intro x heq
        apply hhit
        exact ⟨x, Fin.ext heq⟩
      let g : Fin (k + 1) → Fin k := fun x =>
        if hlt : (f ⟨x.val, by omega⟩).val < (f last).val then
          ⟨(f ⟨x.val, by omega⟩).val, by omega⟩
        else
          ⟨(f ⟨x.val, by omega⟩).val - 1, by
            have := hne x
            have := (f ⟨x.val, by omega⟩).isLt
            omega⟩
      rcases ih g with ⟨x, y, hxy, hg⟩
      refine ⟨⟨x.val, by omega⟩, ⟨y.val, by omega⟩, ?_, ?_⟩
      · intro heq
        have hv : x.val = y.val := congrArg (@Fin.val (k + 2)) heq
        exact hxy (Fin.ext hv)
      · have hgv : (g x).val = (g y).val := congrArg Fin.val hg
        have hnx := hne x
        have hny := hne y
        have hgx : (g x).val = if (f ⟨x.val, by omega⟩).val < (f last).val then
            (f ⟨x.val, by omega⟩).val else (f ⟨x.val, by omega⟩).val - 1 := by
          dsimp [g]
          split <;> rfl
        have hgy : (g y).val = if (f ⟨y.val, by omega⟩).val < (f last).val then
            (f ⟨y.val, by omega⟩).val else (f ⟨y.val, by omega⟩).val - 1 := by
          dsimp [g]
          split <;> rfl
        rw [hgx, hgy] at hgv
        apply Fin.ext
        split at hgv <;> split at hgv <;> omega
