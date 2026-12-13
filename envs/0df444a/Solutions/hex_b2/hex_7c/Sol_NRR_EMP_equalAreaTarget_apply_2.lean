-- Prove2me | solution 2 for NRR.EMP.equalAreaTarget_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:36.028982+00:00
-- url     : https://prove2.me/submissions/9d76a308-c799-442b-a1fd-c62ae5e5d6c6

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Definitions.hex_59.hex_ad.Def_NRR_EMP_AreaVectorTarget
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
open NRR.EMP
theorem solution
    (K : Geometry.ConvexBody Plane) (n : ℕ) (i : Fin n) :
    equalAreaTarget K n i = K.area / n := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold equalAreaTarget; try unfold K.area; first | rfl | simp_all | ring | omega | grind | aesop)
