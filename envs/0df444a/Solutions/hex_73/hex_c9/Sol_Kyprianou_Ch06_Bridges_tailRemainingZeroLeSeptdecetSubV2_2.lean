-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingZeroLeSeptdecetSubV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:15:13.534181+00:00
-- url     : https://prove2.me/submissions/40cff61f-874d-4eaa-9414-7d198b2021f4

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i := by
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
  | (try unfold l.untopD; first | positivity | norm_num | omega | linarith | nlinarith | simp_all | grind)
