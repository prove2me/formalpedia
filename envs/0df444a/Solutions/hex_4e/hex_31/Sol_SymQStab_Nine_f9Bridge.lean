-- Prove2me | solution 1 for SymQStab.Nine.f9Bridge
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T04:28:32.291672+00:00
-- url     : https://prove2.me/submissions/cab0066a-e4a6-47d8-9f40-0e46935cf023

import Mathlib
import Definitions.hex_c7.hex_6a.Def_SymQStabSpec

open SymQStab.Spec (Sq F9)

theorem solution :
    ∀ t : ℝ, 256 * Sq 9 t - 1 = F9 t := by
  intro t
  unfold Sq F9
  have h1 : (((1 + t) / 2) ^ (9:ℝ)) = ((1 + t) / 2) ^ (9:ℕ) := by
    exact_mod_cast Real.rpow_natCast _ 9
  have h2 : (((1 - t) / 2) ^ (9:ℝ)) = ((1 - t) / 2) ^ (9:ℕ) := by
    exact_mod_cast Real.rpow_natCast _ 9
  rw [h1, h2]
  ring
