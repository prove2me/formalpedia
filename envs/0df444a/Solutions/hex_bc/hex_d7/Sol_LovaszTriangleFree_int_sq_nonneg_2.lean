-- Prove2me | solution 2 for LovaszTriangleFree.int_sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:42:04.988295+00:00
-- url     : https://prove2.me/submissions/71a11a6a-3e1f-4936-ab21-d841e2b35c2d

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have hmul : 0 ≤ (-x) * (-x) := Int.mul_nonneg hn hn
    have heq : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega
