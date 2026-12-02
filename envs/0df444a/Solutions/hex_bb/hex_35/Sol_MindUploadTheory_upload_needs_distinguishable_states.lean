-- Prove2me | solution 1 for MindUploadTheory.upload_needs_distinguishable_states
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T14:39:22.500845+00:00
-- url     : https://prove2.me/submissions/5f96e42d-b14c-4cc0-9a16-706f0597dbab

import Mathlib.Data.Fintype.Card

theorem solution {S S' I O : Type*} [Fintype S']
    (step : S → I → S) (out : S → O) (s₀ : S)
    (step' : S' → I → S') (out' : S' → O) (s₀' : S')
    (hemul : ∀ w : List I, out' (w.foldl step' s₀') = out (w.foldl step s₀))
    (D : Finset (List I))
    (hdist : ∀ u ∈ D, ∀ v ∈ D, u ≠ v →
      ∃ w : List I, out ((u ++ w).foldl step s₀) ≠ out ((v ++ w).foldl step s₀)) :
    D.card ≤ Fintype.card S' := by
  classical
  -- The map sending a history `u` to the emulator state it reaches is injective on `D`.
  have hinj : Set.InjOn (fun u : List I => u.foldl step' s₀') (D : Set (List I)) := by
    intro u hu v hv huv
    have huv' : u.foldl step' s₀' = v.foldl step' s₀' := huv
    by_contra hne
    obtain ⟨w, hw⟩ := hdist u hu v hv hne
    apply hw
    rw [← hemul (u ++ w), ← hemul (v ++ w), List.foldl_append, List.foldl_append, huv']
  calc D.card = (D.image (fun u : List I => u.foldl step' s₀')).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card S' := Finset.card_le_univ _
