-- Prove2me | solution 2 for Kyprianou.Ch06.Bridges.tailRemainingDuodecetSubAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T18:01:46.887781+00:00
-- url     : https://prove2.me/submissions/f2f3d87a-9513-47f3-bab9-07964d12b2d8

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t u v w x y z a b c d : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d + 0 = l.untopD 0 - s - t - u - v - w - x - y - z - a - b - c - d := by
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
