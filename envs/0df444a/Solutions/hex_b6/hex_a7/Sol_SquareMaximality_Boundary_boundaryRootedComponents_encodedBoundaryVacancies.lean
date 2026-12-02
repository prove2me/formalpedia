-- Prove2me | solution 1 for SquareMaximality.Boundary.boundaryRootedComponents_encodedBoundaryVacancies
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:18:45.657594+00:00
-- url     : https://prove2.me/submissions/ef09d0bc-0ff0-4298-a85b-3a8e43addc21

import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King
import Definitions.hex_80.hex_50.Def_SquareMaximality_Boundary_SlidingInjection
import Definitions.hex_ea.hex_c8.Def_SquareMaximality_Boundary_KingRuns
import Theorems.hex_f8.hex_54.Thm_SquareMaximality_Boundary_boundaryRootedComponents_boundaryVacancies
import Theorems.hex_50.hex_e1.Thm_SquareMaximality_Boundary_encodedVacancies_subset_grid

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
namespace SquareMaximality.Boundary
theorem _root_.solution
    (R S : ℕ) (A : Finset Point) :
    BoundaryRootedComponents R S
      (boundaryVacancies R S (encodedVacancies R S A)) :=
  boundaryRootedComponents_boundaryVacancies (encodedVacancies_subset_grid R S A)
end SquareMaximality.Boundary
