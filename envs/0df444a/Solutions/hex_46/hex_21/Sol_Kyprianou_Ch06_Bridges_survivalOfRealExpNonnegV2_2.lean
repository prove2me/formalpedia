-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.survivalOfRealExpNonnegV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:13:51.210549+00:00
-- url     : https://prove2.me/submissions/a2628210-5e21-4e53-8588-32a2f99866d3

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06
theorem solution
    (q t : Real) :
    0 ≤ ENNReal.ofReal (Real.exp (-q * t)) := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
  | (try unfold ENNReal.ofReal; try unfold Real.exp; first | positivity | norm_num | omega | linarith | nlinarith | simp_all | grind)
