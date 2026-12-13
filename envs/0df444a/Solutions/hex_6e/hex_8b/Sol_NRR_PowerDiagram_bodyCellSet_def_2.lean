-- Prove2me | solution 2 for NRR.PowerDiagram.bodyCellSet_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:53:18.615671+00:00
-- url     : https://prove2.me/submissions/4b61e748-5736-469e-8dc9-2de7bf25b956

import Mathlib
import Definitions.hex_34.hex_a3.Def_NRR_ConvexBody
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
import Definitions.hex_24.hex_f5.Def_NRR_PowerDiagram_BodyCells
set_option autoImplicit true
open NRR NRR.Geometry MeasureTheory
open NRR NRR.PowerDiagram
variable {n : ℕ}
theorem solution (K : Geometry.ConvexBody Plane) (s : Fin n → Plane) (w : Fin n → ℝ)
    (i : Fin n) :
    bodyCellSet K s w i = (K : Set Plane) ∩ cell s w i := by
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
  | (try unfold Plane; try unfold cell; first | rfl | simp_all | ring | omega | grind | aesop)
