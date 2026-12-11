-- Prove2me | solution 1 for Airr_80HVKY.PermanentCat0Cartier.CommRing.add_mul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T00:55:03.392008+00:00
-- url     : https://prove2.me/submissions/f4e3e6b1-0cf7-4110-b4c5-51f71d42d187

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution {R : Type} (K : CommRing R) (a b c : R) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  have addz : ∀ x : R, K.add x K.zero = x := fun x => by rw [K.add_comm]; exact K.zero_add x
  have negl : ∀ x : R, K.add (K.neg x) x = K.zero := fun x => by rw [K.add_comm]; exact K.add_neg x
  have cancel : ∀ x : R, K.add x x = x → x = K.zero := fun x h => by
    have := congrArg (fun y => K.add y (K.neg x)) h
    simp only [K.add_assoc, K.add_neg, addz] at this
    exact this
  rw [K.mul_comm, K.mul_add, K.mul_comm c a, K.mul_comm c b]
