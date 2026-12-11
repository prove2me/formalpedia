-- Prove2me | solution 2 for Airr_80HVKY.PermanentCat0Cartier.CommRing.mul_neg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:27:11.933373+00:00
-- url     : https://prove2.me/submissions/ac08c254-9541-49a7-bf7f-ae313bb4c72f

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY
import Theorems.hex_54.hex_49.Thm_Airr_80HVKY_PermanentCat0Cartier_CommRing_add_zero
import Theorems.hex_7b.hex_03.Thm_Airr_80HVKY_PermanentCat0Cartier_CommRing_mul_zero

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution {R : Type} (K : CommRing R) (a b : R) :
    K.mul a (K.neg b) = K.neg (K.mul a b) := by
  have h : K.add (K.mul a b) (K.mul a (K.neg b)) = K.zero := by
    rw [← K.mul_add, K.add_neg, K.mul_zero]
  have h2 := congrArg (fun z => K.add (K.neg (K.mul a b)) z) h
  rw [← K.add_assoc, K.add_comm (K.neg (K.mul a b)) (K.mul a b), K.add_neg, K.zero_add, K.add_zero] at h2
  exact h2
