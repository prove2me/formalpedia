-- Prove2me | solution 1 for SquareMaximality.Dual.disjoint_boundary_interior_dualEdges
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:33:44.559805+00:00
-- url     : https://prove2.me/submissions/eafae40a-e994-4c44-a765-a744c2dc33b9

import Definitions.hex_2e.hex_82.Def_SquareMaximality_Dual_Encoding
import Definitions.hex_4a.hex_a5.Def_SquareMaximality_Boundary_Canonical
import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Theorems.hex_fc.hex_92.Thm_SquareMaximality_Dual_kingSeparated_boundary_interior
import Theorems.hex_e7.hex_2a.Thm_SquareMaximality_Dual_disjoint_vacancyDualEdges_of_kingSeparated


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
namespace SquareMaximality.Dual
theorem _root_.solution
    (R S : ℕ) (A : Finset Point)
    (i : Fin (Boundary.canonicalInteriorCount R S A)) :
    Disjoint (vacancyDualEdges (canonicalBoundaryPrimal R S A))
      (vacancyDualEdges (canonicalInteriorPrimal R S A i)) := by
  apply disjoint_vacancyDualEdges_of_kingSeparated
  exact kingSeparated_boundary_interior R S A i
end SquareMaximality.Dual
