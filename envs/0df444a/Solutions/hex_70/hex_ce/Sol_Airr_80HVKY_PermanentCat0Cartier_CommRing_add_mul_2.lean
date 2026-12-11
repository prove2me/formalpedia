-- Prove2me | solution 2 for Airr_80HVKY.PermanentCat0Cartier.CommRing.add_mul
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:56:27.923027+00:00
-- url     : https://prove2.me/submissions/697e25c7-6ab8-4702-8f56-e0ef955f4b27

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution {R : Type} (K : CommRing R) (a b c : R) :
    K.mul (K.add a b) c = K.add (K.mul a c) (K.mul b c) := by
  rw [K.mul_comm, K.mul_add, K.mul_comm c a, K.mul_comm c b]
