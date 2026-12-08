-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingZeroLeOctdecetSubV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:15:34.580086+00:00
-- url     : https://prove2.me/submissions/ae8ee6e2-a6e8-4e6c-ab10-4eab362034bb

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t u v w x y z a b c d e f g h i j : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d - e - f - g - h - i - j := by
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
