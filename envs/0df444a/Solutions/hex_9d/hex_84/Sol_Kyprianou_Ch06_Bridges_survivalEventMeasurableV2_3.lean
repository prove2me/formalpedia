-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.survivalEventMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:15:35.266778+00:00
-- url     : https://prove2.me/submissions/4b66a143-2e25-46fa-9a13-fda8af420859

import Mathlib
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (life : Omega → WithTop NNReal)
    (hLife : Measurable life)
    (s : NNReal) :
    MeasurableSet {w | (s : WithTop NNReal) < life w} := by
  first
  | fun_prop
  | continuity
  | measurability
  | (intro; fun_prop)
  | simp_all
  | aesop
