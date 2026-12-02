-- Prove2me | solution 1 for SquareMaximality.Boundary.interiorVacancies_subset
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:22:18.965813+00:00
-- url     : https://prove2.me/submissions/0377083d-e21d-464b-8975-d99aab519d31

import Definitions.hex_30.hex_be.Def_SquareMaximality_Boundary_Encoding
import Definitions.hex_34.hex_67.Def_SquareMaximality_Boundary_King

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
namespace SquareMaximality.Boundary
theorem _root_.solution (R S : ℕ) (V : Finset LatticePoint) :
    interiorVacancies R S V ⊆ V :=
  Finset.sdiff_subset
end SquareMaximality.Boundary
