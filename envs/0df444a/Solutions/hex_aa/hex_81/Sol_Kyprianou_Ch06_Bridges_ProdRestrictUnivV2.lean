-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.ProdRestrictUnivV2
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-01T12:15:28.892102+00:00
-- url     : https://prove2.me/submissions/a15bf2b6-b37e-4901-a61a-ee98927f1423

import Mathlib
open MeasureTheory
set_option autoImplicit false
theorem solution (E : Type) [MeasurableSpace E] (mu : Measure (NNReal × E)) :
    mu.restrict (Set.univ : Set (NNReal × E)) = mu := by
  simp
