-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingZeroLeDecetSubV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T20:13:54.235706+00:00
-- url     : https://prove2.me/submissions/d18682fb-5487-45c3-9a8a-74c1aa2163e7

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t u v w x y z a b : NNReal) :
    0 ≤ l.untopD 0 - s - t - u - v - w - x - y - z - a - b := by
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
