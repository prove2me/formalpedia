-- Prove2me | solution 1 for Airr_80HVKY.PermanentCat0Cartier.perm_det_char2_collapse
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T01:13:55.272749+00:00
-- url     : https://prove2.me/submissions/f4bea11a-e480-46bc-b51a-a2790da2e0b1

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution {R : Type} (K : CommRing R)
    (hChar2 : ∀ x : R, K.add x x = K.zero) (perms : List (Bool × R)) :
    sumPerRing K perms = sumDetRing K perms := by
  have hneg : ∀ x : R, K.neg x = x := by
    intro x
    have h0 : ∀ a : R, K.add a K.zero = a := fun a => by rw [K.add_comm]; exact K.zero_add a
    calc K.neg x = K.add K.zero (K.neg x) := (K.zero_add _).symm
      _ = K.add (K.add x x) (K.neg x) := by rw [hChar2]
      _ = K.add x (K.add x (K.neg x)) := K.add_assoc _ _ _
      _ = K.add x K.zero := by rw [K.add_neg]
      _ = x := h0 x
  induction perms with
  | nil => rfl
  | cons p tl ih =>
    obtain ⟨s, v⟩ := p
    simp only [sumPerRing, sumDetRing, ih]
    cases s <;> simp [hneg]
