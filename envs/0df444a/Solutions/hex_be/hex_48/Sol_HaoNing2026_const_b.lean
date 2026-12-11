-- Prove2me | solution 1 for HaoNing2026.const_b
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T04:00:29.214546+00:00
-- url     : https://prove2.me/submissions/bbefbc30-c825-4c5d-b95a-69096cf11234

import Definitions.hex_98.hex_42.Def_HaoNing2026_Defs
import Mathlib

open HaoNing2026

theorem solution {Z : Type*} [AddCommGroup Z] {k : ℕ} (a : Fin k → Z)
    (ha : Function.Injective a) (c : Z) : HasDistinctSums a (fun _ => c) := by
  refine ⟨1, fun i j h => ha ?_⟩
  exact add_right_cancel (b := c) h
