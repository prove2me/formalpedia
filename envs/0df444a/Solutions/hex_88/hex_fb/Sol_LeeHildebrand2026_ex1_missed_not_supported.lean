-- Prove2me | solution 1 for LeeHildebrand2026.ex1_missed_not_supported
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-10T09:24:26.510096+00:00
-- url     : https://prove2.me/submissions/ecbc5ea2-18dd-41b1-8287-6173f8f37c0b

import Definitions.hex_cc.hex_ca.Def_LeeHildebrand2026_Defs
import Mathlib
open LeeHildebrand2026

open Finset

theorem solution :
    ¬ SupportedOn (![0, 1/3, 0, 2/3] : Fin 4 → ℝ) {2, 3} ∧
    ¬ SupportedOn (![0, 1/3, 2/3, 0] : Fin 4 → ℝ) {2, 3} ∧
    ¬ SupportedOn (![0, 2/3, 0, 1/3] : Fin 4 → ℝ) {2, 3} := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have := h 1 (by decide) <;> norm_num at this


