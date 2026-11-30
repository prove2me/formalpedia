-- Prove2me | solution 1 for NRR.PowerDiagram.mem_cell
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:21:22.112869+00:00
-- url     : https://prove2.me/submissions/4c2d2230-f307-4b53-81fa-54be8dfab4f6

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
namespace NRR.PowerDiagram
theorem _root_.solution (s : Fin n → E2) (w : Fin n → ℝ) (i : Fin n) (x : E2) :
    x ∈ cell s w i ↔ ∀ j, powerDist s w i x ≤ powerDist s w j x := Iff.rfl
end NRR.PowerDiagram
