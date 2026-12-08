-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.priorRestrictUnivEqV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:06:20.217358+00:00
-- url     : https://prove2.me/submissions/27c18359-eb96-4a62-9e89-ce533feed497

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06 Set
theorem solution
    (mu : Measure (NNReal × ExcursionMarkV2)) (s : NNReal) :
    ((mu.restrict {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) Set.univ = mu {a : NNReal × ExcursionMarkV2 | a.1 ≤ s}) := by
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
  | (try unfold ExcursionMarkV2; first | omega | linarith | nlinarith | positivity | gcongr | simp_all | grind)
