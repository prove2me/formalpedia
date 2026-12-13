-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailShiftPreimageMeasurableV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:27:48.174147+00:00
-- url     : https://prove2.me/submissions/0515480c-6d31-49ef-a5aa-5bf40b920de7

import Mathlib
import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set
theorem solution
    (s : NNReal) (S : Set (NNReal × ExcursionMarkV2)) :
    MeasurableSet S → MeasurableSet ((fun a : NNReal × ExcursionMarkV2 => (a.1 - s, a.2)) ⁻¹' S) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold ExcursionMarkV2; first | fun_prop | continuity | measurability | simp_all | aesop)
