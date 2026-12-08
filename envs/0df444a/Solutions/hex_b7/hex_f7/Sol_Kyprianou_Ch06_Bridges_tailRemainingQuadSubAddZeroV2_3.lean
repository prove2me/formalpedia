-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.tailRemainingQuadSubAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:54:31.307216+00:00
-- url     : https://prove2.me/submissions/c772d13b-f09b-4923-9aed-770475b04953

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t u v : NNReal) :
    l.untopD 0 - s - t - u - v + 0 = l.untopD 0 - s - t - u - v := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold l.untopD; first | rfl | ring | abel | norm_num | simp_all | grind)
