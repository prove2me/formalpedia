-- Prove2me | solution 2 for NRR.EMP.areaVec_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:53:18.538571+00:00
-- url     : https://prove2.me/submissions/993e97a9-9fdd-4931-833e-ba5101d4aa56

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_ca.hex_14.Def_NRR_PowerDiagram_CellAreaVector
import Definitions.hex_b5.hex_1c.Def_NRR_EMP_WeightSpace
import Definitions.hex_a3.hex_b8.Def_NRR_EMP_EqualAreaWeights
import Theorems.hex_9a.hex_ba.Thm_NRR_PowerDiagram_areaVec_apply
attribute [local simp] NRR.PowerDiagram.areaVec_apply


set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody
open NRR
variable {n : ℕ}
open NRR.EMP
theorem solution
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ) (i : Fin n) :
    areaVec K s w i = NRR.PowerDiagram.areaVec K s w i := by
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
  | (try unfold areaVec; try unfold NRR.PowerDiagram.areaVec; first | rfl | simp_all | ring | omega | grind | aesop)
