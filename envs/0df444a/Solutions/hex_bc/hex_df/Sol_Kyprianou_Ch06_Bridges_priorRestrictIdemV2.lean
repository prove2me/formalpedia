-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.priorRestrictIdemV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T08:11:48.126009+00:00
-- url     : https://prove2.me/submissions/27173fff-5b60-4d18-95f3-fb3ffefd8a5a

import Mathlib
open MeasureTheory
set_option autoImplicit false

theorem solution {X : Type} [MeasurableSpace X] (mu : Measure (NNReal × X))
    (s : NNReal) :
    (mu.restrict {a : NNReal × X | a.1 <= s}).restrict {a : NNReal × X | a.1 <= s} =
      mu.restrict {a : NNReal × X | a.1 <= s} := by
  have hmeas : MeasurableSet {a : NNReal × X | a.1 <= s} :=
    measurable_fst measurableSet_Iic
  rw [Measure.restrict_restrict hmeas, Set.inter_self]
