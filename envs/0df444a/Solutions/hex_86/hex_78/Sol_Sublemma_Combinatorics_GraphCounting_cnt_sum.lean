-- Prove2me | solution 1 for Sublemma.Combinatorics.GraphCounting.cnt_sum
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-16T05:34:50.348621+00:00
-- url     : https://prove2.me/submissions/85a3fe1c-57e8-477f-855a-eef868003024

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Ring.Defs
import Mathlib.Combinatorics.SimpleGraph.Sum
import Mathlib.Data.Fintype.BigOperators
import Definitions.hex_82.hex_c0.Def_Sublemma_GraphCounting_cnt

open Sublemma.Combinatorics.GraphCounting

theorem solution {V W C A : Type*} [Fintype V] [Fintype W] [Fintype C] [CommSemiring A]
    (G : SimpleGraph V) (H : SimpleGraph W) (R : C → C → Prop)
    (w : C → A) : cnt (G ⊕g H) R w = cnt G R w * cnt H R w := by
  classical
  unfold cnt
  let : DecidableEq (V ⊕ W) := Classical.typeDecidableEq _
  rw [Fintype.sum_mul_sum, ← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (M := A) (Equiv.sumArrowEquivProdArrow V W C) _ _ ?_
  intro f
  rw [Fintype.prod_sum_type, ite_mul, mul_ite, zero_mul, mul_zero]
  simp [Sum.forall, ite_and]
  congr 1
