-- Prove2me | solution 1 for ConLeche.SetTheory.mem_power_iff_subset
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-11-30T02:25:27.389553+00:00
-- url     : https://prove2.me/submissions/2f70f847-74bc-41fe-94b0-260ce9d4f9b8

import Mathlib
import Definitions.hex_ba.hex_24.Def_conleche_set_theory_core

universe u

theorem solution {V : Type u} [ConLeche.SetTheory V] {z x : V} :
    ConLeche.SetTheory.Mem z (ConLeche.SetTheory.power x) ↔
      ConLeche.SetTheory.Subset z x := by
  simpa [ConLeche.SetTheory.Subset] using
    (ConLeche.SetTheory.mem_power (V := V) (z := z) (x := x))
