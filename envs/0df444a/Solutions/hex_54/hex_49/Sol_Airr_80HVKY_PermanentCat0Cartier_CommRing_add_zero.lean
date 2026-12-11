-- Prove2me | solution 1 for Airr_80HVKY.PermanentCat0Cartier.CommRing.add_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:56:11.475113+00:00
-- url     : https://prove2.me/submissions/09b16e8c-e30d-4d92-8745-203c4a4fe685

import Definitions.hex_fd.hex_38.Def_PermanentCat0Cartier_80HVKY

open Airr_80HVKY.PermanentCat0Cartier Airr_80HVKY.PermanentCat0Cartier.CommRing Airr_80HVKY PermanentCat0Cartier CommRing

theorem solution {R : Type} (K : CommRing R) (a : R) : K.add a K.zero = a := by
  rw [K.add_comm, K.zero_add]
