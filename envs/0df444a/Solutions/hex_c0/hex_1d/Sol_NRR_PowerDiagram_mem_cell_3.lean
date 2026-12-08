-- Prove2me | solution 3 for NRR.PowerDiagram.mem_cell
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:04:37.939427+00:00
-- url     : https://prove2.me/submissions/cda51e7d-62de-4530-b6b2-79aaf77aa6c3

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
  try intros
  first
  | exact Iff.rfl
  | tauto
  | simp
  | simp_all
  | (constructor <;> intro h <;> simp_all <;> first | omega | linarith | grind | aesop)
  | grind
  | aesop
  | (try unfold cell; try unfold powerDist; first | tauto | simp_all | grind | aesop)
