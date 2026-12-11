-- Prove2me | solution 2 for Airr_80HVKY.PermanentCat0Cartier.perm_det_char2_collapse
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:28:47.716032+00:00
-- url     : https://prove2.me/submissions/9833b5a3-cd82-4743-9aba-0259cd3a1a5f

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY
import Theorems.hex_54.hex_49.Thm_Airr_80HVKY_PermanentCat0Cartier_CommRing_add_zero

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution {R : Type} (K : CommRing R)
    (hChar2 : ∀ x : R, K.add x x = K.zero) (perms : List (Bool × R)) :
    sumPerRing K perms = sumDetRing K perms := by
  have hneg_eq : ∀ x : R, K.neg x = x := by
    intro x
    have h := congrArg (fun z => K.add (K.neg x) z) (hChar2 x)
    rw [← K.add_assoc, K.add_comm (K.neg x) x, K.add_neg, K.zero_add, K.add_zero] at h
    exact h.symm
  induction perms with
  | nil => rfl
  | cons hd tl ih =>
      rcases hd with ⟨sgn, v⟩
      simp only [sumPerRing, sumDetRing]
      cases sgn
      · simp [hneg_eq v, ih]
      · simp [ih]
