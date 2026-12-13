-- Prove2me | solution 2 for Sqrt6KissingBound.measurableSet_centeredBody
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:27:49.376151+00:00
-- url     : https://prove2.me/submissions/c9890896-a235-4b1a-b7f4-2906564cb253

import Mathlib
import Definitions.hex_ed.hex_bf.Def_Sqrt6KissingBound_CenteredBicone
import Definitions.hex_fd.hex_2f.Def_Sqrt6KissingBound_CenteredBody
set_option autoImplicit true
open Sqrt6KissingBound
noncomputable section
open Set Metric MeasureTheory
theorem solution {k : ℕ}
    {S : Set (EuclideanSpace ℝ (Fin (k + 2)))} (hS : MeasurableSet S)
    (x : EuclideanSpace ℝ (Fin (k + 2))) :
    MeasurableSet (centeredBody k S x) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold centeredBody; first | fun_prop | continuity | measurability | simp_all | aesop)
