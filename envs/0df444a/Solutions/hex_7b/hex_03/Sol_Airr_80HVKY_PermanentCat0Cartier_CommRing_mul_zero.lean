-- Prove2me | solution 1 for Airr_80HVKY.PermanentCat0Cartier.CommRing.mul_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:55:02.206987+00:00
-- url     : https://prove2.me/submissions/5eb80ffa-639a-43f4-97d6-c35c9339a12a

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution {R : Type} (K : CommRing R) (a : R) : K.mul a K.zero = K.zero := by
  have addz : ∀ x : R, K.add x K.zero = x := fun x => by rw [K.add_comm]; exact K.zero_add x
  have negl : ∀ x : R, K.add (K.neg x) x = K.zero := fun x => by rw [K.add_comm]; exact K.add_neg x
  have cancel : ∀ x : R, K.add x x = x → x = K.zero := fun x h => by
    have := congrArg (fun y => K.add y (K.neg x)) h
    simp only [K.add_assoc, K.add_neg, addz] at this
    exact this
  apply cancel
  rw [← K.mul_add, K.zero_add]
