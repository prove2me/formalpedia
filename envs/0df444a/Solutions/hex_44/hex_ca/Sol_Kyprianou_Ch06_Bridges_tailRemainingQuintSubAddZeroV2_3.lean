-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.tailRemainingQuintSubAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T16:19:49.071506+00:00
-- url     : https://prove2.me/submissions/3b4959dd-fafa-4035-bd8f-9e1aae5b9482

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t u v w : NNReal) :
    l.untopD 0 - s - t - u - v - w + 0 = l.untopD 0 - s - t - u - v - w := by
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
