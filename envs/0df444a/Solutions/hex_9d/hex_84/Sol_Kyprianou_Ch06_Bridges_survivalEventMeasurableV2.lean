-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.survivalEventMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T00:07:17.852377+00:00
-- url     : https://prove2.me/submissions/76c6774f-4450-4e59-9b80-2a9e485ec513

import Mathlib
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal)
    (hLife : Measurable life)
    (s : NNReal) :
    MeasurableSet {w | (s : WithTop NNReal) < life w} := by
  have hIoi : MeasurableSet (Set.Ioi (s : WithTop NNReal)) :=
    measurableSet_Ioi
  have hPre : MeasurableSet (life ⁻¹' (Set.Ioi (s : WithTop NNReal))) :=
    hLife hIoi
  have hEq : {w | (s : WithTop NNReal) < life w} = life ⁻¹' (Set.Ioi (s : WithTop NNReal)) := by
    rfl
  rw [hEq]
  exact hPre
