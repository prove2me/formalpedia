-- Prove2me | solution 1 for NRR.PowerDiagram.continuous_sepOffset_weights
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:38:56.102572+00:00
-- url     : https://prove2.me/submissions/f75dbf74-0162-49e5-bd2a-3af2d7915e37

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
namespace NRR.PowerDiagram
theorem _root_.solution
    (s : Fin n → Plane) (i : Fin n) :
    Continuous fun w : Fin n → ℝ => fun j => sepOffset s w i j := by
  refine continuous_pi fun j => ?_
  unfold sepOffset
  fun_prop
end NRR.PowerDiagram
