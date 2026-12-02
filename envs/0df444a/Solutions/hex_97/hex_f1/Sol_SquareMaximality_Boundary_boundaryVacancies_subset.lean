-- Prove2me | solution 1 for SquareMaximality.Boundary.boundaryVacancies_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:22:10.925683+00:00
-- url     : https://prove2.me/submissions/158f85ba-317e-4a10-b443-2cd759560c91

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
namespace SquareMaximality.Boundary
theorem _root_.solution (R S : ℕ) (V : Finset LatticePoint) :
    boundaryVacancies R S V ⊆ V := by
  classical
  exact Finset.filter_subset _ _
end SquareMaximality.Boundary
