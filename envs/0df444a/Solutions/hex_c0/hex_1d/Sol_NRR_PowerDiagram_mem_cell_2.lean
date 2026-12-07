-- Prove2me | solution 2 for NRR.PowerDiagram.mem_cell
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:54:08.151047+00:00
-- url     : https://prove2.me/submissions/3c985453-94d7-47b6-a70a-12a203fe4eb9

import Mathlib
import Definitions.hex_21.hex_fc.Def_NRR_PowerDiagram_Defs
import Definitions.hex_d0.hex_58.Def_NRR_PowerDiagram_CellAlgebra
import Definitions.hex_0e.hex_69.Def_NRR_HalfSpace
import Definitions.hex_43.hex_07.Def_NRR_PowerDiagram_CellGeometry
set_option autoImplicit true
open NRR
open scoped RealInnerProductSpace
open NRR NRR.PowerDiagram
variable {n : ℕ}
theorem solution (s : Fin n → E2) (w : Fin n → ℝ) (i : Fin n) (x : E2) :
    x ∈ cell s w i ↔ ∀ j, powerDist s w i x ≤ powerDist s w j x := by 
  exact Iff.rfl
