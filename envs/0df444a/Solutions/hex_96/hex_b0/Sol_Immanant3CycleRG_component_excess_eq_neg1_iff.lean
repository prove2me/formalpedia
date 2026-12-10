-- Prove2me | solution 1 for Immanant3CycleRG.component_excess_eq_neg1_iff
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T18:59:04.368008+00:00
-- url     : https://prove2.me/submissions/ab135b73-ffd2-4d9d-8b8f-85ddd4be695f

import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem solution (V e : Int) (hV : 2 ≤ V) (he : V - 1 ≤ e) :
    (3 * e - 2 * V = -1) ↔ (V = 2 ∧ e = 1) := by
  constructor
  · intro h; exact ⟨by omega, by omega⟩
  · intro ⟨h1, h2⟩; omega
