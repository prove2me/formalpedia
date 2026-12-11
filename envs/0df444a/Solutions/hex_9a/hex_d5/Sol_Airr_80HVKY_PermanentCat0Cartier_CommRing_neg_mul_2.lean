-- Prove2me | solution 2 for Airr_80HVKY.PermanentCat0Cartier.CommRing.neg_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:27:23.75359+00:00
-- url     : https://prove2.me/submissions/627c4c5a-2ea1-4560-abc3-acb8c1a65f57

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY
import Theorems.hex_5a.hex_b2.Thm_Airr_80HVKY_PermanentCat0Cartier_CommRing_mul_neg

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution {R : Type} (K : CommRing R) (a b : R) :
    K.mul (K.neg a) b = K.neg (K.mul a b) := by
  rw [K.mul_comm, K.mul_neg, K.mul_comm]
