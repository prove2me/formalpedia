-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivalMonoV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T04:17:33.416659+00:00
-- url     : https://prove2.me/submissions/19cb9a1c-bd82-4d3e-b618-7739f4455792

import Mathlib
open MeasureTheory Filter
open scoped NNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} (life : Omega → WithTop NNReal) (s t : NNReal) (h : s ≤ t) :
    {w : Omega | (t : WithTop NNReal) < life w} ⊆ {w : Omega | (s : WithTop NNReal) < life w} := by
  intro w hw
  simp only [Set.mem_setOf_eq] at hw ⊢
  calc (s : WithTop NNReal) ≤ (t : WithTop NNReal) := by exact_mod_cast h
    _ < life w := hw
