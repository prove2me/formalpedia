-- Prove2me | solution 1 for SquareMaximality.Boundary.boundaryVacancies_disjoint_interiorVacancies
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:24:21.457505+00:00
-- url     : https://prove2.me/submissions/397e4673-b72f-41e8-b47d-88186f8c0a60

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
namespace SquareMaximality.Boundary
theorem _root_.solution
    (R S : ℕ) (V : Finset LatticePoint) :
    Disjoint (boundaryVacancies R S V) (interiorVacancies R S V) := by
  exact Finset.disjoint_sdiff
end SquareMaximality.Boundary
