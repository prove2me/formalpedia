-- Prove2me | solution 2 for NRR.PowerDiagram.continuous_sepOffset_weights
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:53:54.311342+00:00
-- url     : https://prove2.me/submissions/713a3bdd-e661-41ac-8326-0c8cb4987cec

import Mathlib
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_d0.hex_58.Def_NRR_PowerDiagram_CellAlgebra
import Definitions.hex_34.hex_c7.Def_NRR_Geometry_HalfspaceFiniteIntersectionAreaContinuity
import Definitions.hex_72.hex_d0.Def_NRR_PowerDiagram_CellAreaContinuityWeights
set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.PowerDiagram
variable {n : ℕ}
theorem solution
    (s : Fin n → Plane) (i : Fin n) :
    Continuous fun w : Fin n → ℝ => fun j => sepOffset s w i j := by 
  first | fun_prop | continuity | exact continuous_const | exact continuous_id | (refine continuous_pi fun _ => ?_; fun_prop)
