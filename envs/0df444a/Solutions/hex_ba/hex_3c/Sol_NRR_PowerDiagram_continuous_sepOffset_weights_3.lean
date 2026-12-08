-- Prove2me | solution 3 for NRR.PowerDiagram.continuous_sepOffset_weights
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:43:13.463324+00:00
-- url     : https://prove2.me/submissions/e0cc9436-15f3-4b58-985b-0a594e4ec505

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
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold sepOffset; first | fun_prop | continuity | measurability | simp_all | aesop)
