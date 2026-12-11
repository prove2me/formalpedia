-- Prove2me | solution 2 for Airr_8JABWM.SteinhausLittlewood.u3_exact_unitary
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:15:57.173869+00:00
-- url     : https://prove2.me/submissions/edfe0845-7a3f-4c25-ba37-95d718225671

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem solution :
    (∀ i : Fin 3, U3gram i i = ⟨5329, 0⟩) ∧
    (∀ i j : Fin 3, i ≠ j → U3gram i j = GInt.zero) := by
  decide
