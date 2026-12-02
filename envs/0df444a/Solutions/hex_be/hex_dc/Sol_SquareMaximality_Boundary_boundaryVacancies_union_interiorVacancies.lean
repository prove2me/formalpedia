-- Prove2me | solution 1 for SquareMaximality.Boundary.boundaryVacancies_union_interiorVacancies
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:24:26.588207+00:00
-- url     : https://prove2.me/submissions/71ca537f-01d6-421e-8892-edd532ad2fd9

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Theorems.hex_97.hex_f1.Thm_SquareMaximality_Boundary_boundaryVacancies_subset

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
namespace SquareMaximality.Boundary
theorem _root_.solution
    (R S : ℕ) (V : Finset LatticePoint) :
    boundaryVacancies R S V ∪ interiorVacancies R S V = V := by
  classical
  rw [Finset.union_comm]
  exact Finset.sdiff_union_of_subset (boundaryVacancies_subset R S V)
end SquareMaximality.Boundary
