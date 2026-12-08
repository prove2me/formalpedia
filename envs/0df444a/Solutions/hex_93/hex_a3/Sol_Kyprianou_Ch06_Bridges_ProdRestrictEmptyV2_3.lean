-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.ProdRestrictEmptyV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:09:24.370482+00:00
-- url     : https://prove2.me/submissions/20fbc0ba-a511-440f-9419-2578fe93eebb

import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
open MeasureTheory
set_option autoImplicit false
theorem solution
    (E : Type) [MeasurableSpace E] (mu : Measure (NNReal × E)) :
    mu.restrict (∅ : Set (NNReal × E)) = 0 := by
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; try ring; try abel)
  | (field_simp; ring)
  | (ext; simp)
  | grind
  | aesop
