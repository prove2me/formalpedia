-- Prove2me | solution 1 for NRR.PowerDiagram.bodyCellSet_eq_finiteHalfspaceIntersection
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T00:38:46.367208+00:00
-- url     : https://prove2.me/submissions/2ae49853-3560-4ca5-ad90-bff9ca15e751

import Mathlib
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
import Definitions.hex_d0.hex_58.Def_NRR_PowerDiagram_CellAlgebra
import Definitions.hex_34.hex_c7.Def_NRR_Geometry_HalfspaceFiniteIntersectionAreaContinuity
import Definitions.hex_72.hex_d0.Def_NRR_PowerDiagram_CellAreaContinuityWeights
import Theorems.hex_6e.hex_8b.Thm_NRR_PowerDiagram_bodyCellSet_def
import Theorems.hex_1a.hex_31.Thm_NRR_PowerDiagram_cell_eq_iInter_halfspace
attribute [local simp] NRR.PowerDiagram.bodyCellSet_def



set_option autoImplicit true
open NRR NRR.Geometry NRR.Geometry.ConvexBody MeasureTheory
open scoped RealInnerProductSpace
open NRR NRR.PowerDiagram
variable {n : ℕ}
namespace NRR.PowerDiagram
theorem _root_.solution
    (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ) (i : Fin n) :
    bodyCellSet K s w i =
      finiteHalfspaceIntersection K (fun j => sepNormal s i j)
        (fun j => sepOffset s w i j) := by
  rw [bodyCellSet_def, cell_eq_iInter_halfspace]
  rfl
end NRR.PowerDiagram
