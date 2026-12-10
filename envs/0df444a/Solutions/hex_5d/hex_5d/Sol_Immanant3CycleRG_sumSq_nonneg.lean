-- Prove2me | solution 1 for Immanant3CycleRG.sumSq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-10T18:58:34.786637+00:00
-- url     : https://prove2.me/submissions/b8c1b65b-9799-4db9-8c82-ae089cfd1180

import Mathlib
import Definitions.hex_71.hex_92.Def_Immanant3CycleRG_9HAAW5

open Immanant3CycleRG

theorem solution (xs : List Int) : 0 ≤ sumSq xs := by
  induction xs with
  | nil => simp [sumSq]
  | cons x xs ih => simp only [sumSq]; nlinarith [mul_self_nonneg x]
