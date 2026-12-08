-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.tailRemainingSeptSubAddZeroV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T17:29:13.318842+00:00
-- url     : https://prove2.me/submissions/223ad0f5-be44-4a1c-afa3-08658250a03a

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t u v w x y : NNReal) :
    l.untopD 0 - s - t - u - v - w - x - y + 0 = l.untopD 0 - s - t - u - v - w - x - y := by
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
