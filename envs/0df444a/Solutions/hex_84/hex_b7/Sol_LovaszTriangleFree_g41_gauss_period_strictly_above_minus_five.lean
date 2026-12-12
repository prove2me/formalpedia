-- Prove2me | solution 1 for LovaszTriangleFree.g41_gauss_period_strictly_above_minus_five
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T00:42:38.385657+00:00
-- url     : https://prove2.me/submissions/24eb33ac-c015-46ea-a2f5-4d369b4ecfa4

import Definitions.hex_2b.hex_c5.Def_LovaszTriangleFree_830A0G
import Theorems.hex_bc.hex_d7.Thm_LovaszTriangleFree_int_sq_nonneg

open LovaszTriangleFree LovaszTriangleFree.F4

theorem solution (t : Int) (ht : 0 ≤ t) :
    g41Poly (-5 - t) = t * t * t * t + 19 * (t * t * t) + 120 * (t * t) + 257 * t + 31 ∧
    0 < g41Poly (-5 - t) := by
  have hid : g41Poly (-5 - t) = t * t * t * t + 19 * (t * t * t) + 120 * (t * t) + 257 * t + 31 := by
    unfold g41Poly
    grind
  refine ⟨hid, ?_⟩
  rw [hid]
  have ht2 : 0 ≤ t * t := int_sq_nonneg t
  have ht3 : 0 ≤ t * t * t := Int.mul_nonneg ht2 ht
  have ht4 : 0 ≤ t * t * t * t := Int.mul_nonneg ht3 ht
  omega
