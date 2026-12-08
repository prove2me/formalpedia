-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.tailRemainingAddZeroRestoreV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:03:25.389551+00:00
-- url     : https://prove2.me/submissions/857ccfd3-39ad-4258-b6be-7da8dbe5b76c

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s : NNReal) :
    l.untopD 0 - s + 0 = l.untopD 0 - s := by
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
