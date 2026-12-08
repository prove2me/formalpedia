-- Prove2me | solution 3 for Kyprianou.Ch06.Bridges.tailRemainingZeroAddTripleSubV2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:54:30.99269+00:00
-- url     : https://prove2.me/submissions/d8a8aefa-b753-42fe-bdf0-8b18f8d580f2

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
open scoped NNReal ENNReal
open Kyprianou.Ch06
theorem solution
    (l : WithTop NNReal) (s t u : NNReal) :
    0 + (l.untopD 0 - s - t - u) = l.untopD 0 - s - t - u := by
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
