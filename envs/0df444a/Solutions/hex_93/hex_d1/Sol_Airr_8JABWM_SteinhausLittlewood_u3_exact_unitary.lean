-- Prove2me | solution 1 for Airr_8JABWM.SteinhausLittlewood.u3_exact_unitary
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:14:25.916843+00:00
-- url     : https://prove2.me/submissions/1b83c970-c043-4e05-a48c-67e3e256a1a2

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem solution :
    (∀ i : Fin 3, U3gram i i = ⟨5329, 0⟩) ∧
    (∀ i j : Fin 3, i ≠ j → U3gram i j = GInt.zero) := by
  refine ⟨by decide, by decide⟩
