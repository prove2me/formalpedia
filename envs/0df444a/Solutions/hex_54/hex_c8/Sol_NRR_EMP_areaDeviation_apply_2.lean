-- Prove2me | solution 2 for NRR.EMP.areaDeviation_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:04:41.363481+00:00
-- url     : https://prove2.me/submissions/8cb2f51c-d692-4dd0-8918-b060cd1508cf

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
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ) (i : Fin n) :
    areaDeviation K s w i = EMP.areaVec K s w i - EMP.equalAreaTarget K n i := by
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
  | (try unfold areaDeviation; try unfold EMP.areaVec; try unfold EMP.equalAreaTarget; first | rfl | simp_all | ring | omega | grind | aesop)
