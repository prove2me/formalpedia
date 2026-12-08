-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.ofRealLtTopV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:14:00.981189+00:00
-- url     : https://prove2.me/submissions/74718616-ccd0-40f8-9942-097e5d0182e6

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06
theorem solution
    (q : Real) :
    ENNReal.ofReal q < ⊤ := by
  try intros
  first
  | exact le_rfl
  | exact bot_le
  | exact le_top
  | omega
  | linarith
  | nlinarith
  | norm_num
  | positivity
  | gcongr
  | (simp_all; first | omega | linarith | nlinarith | positivity | gcongr | norm_num)
  | grind
  | aesop
  | (try unfold ENNReal.ofReal; first | omega | linarith | nlinarith | positivity | gcongr | simp_all | grind)
