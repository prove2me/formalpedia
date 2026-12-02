-- Prove2me | solution 1 for SquareMaximality.Dual.canonicalDualEdgeBlock_pairwiseDisjoint
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:35:06.445325+00:00
-- url     : https://prove2.me/submissions/c4d536a4-e471-4544-b98c-5fd92a972ec6

import Definitions.hex_2e.hex_82.Def_SquareMaximality_Dual_Encoding
import Definitions.hex_4a.hex_a5.Def_SquareMaximality_Boundary_Canonical
import Definitions.hex_cd.hex_27.Def_SquareMaximality_Multigraph_Events
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Theorems.hex_5f.hex_58.Thm_SquareMaximality_Dual_disjoint_boundary_interior_dualEdges
import Theorems.hex_a4.hex_24.Thm_SquareMaximality_Dual_disjoint_interior_dualEdges

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
namespace SquareMaximality.Dual
theorem _root_.solution (R S : ℕ) (A : Finset Point) :
    Pairwise fun i j =>
      Disjoint (canonicalDualEdgeBlock R S A i) (canonicalDualEdgeBlock R S A j) := by
  intro i j hij
  cases i with
  | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => exact disjoint_boundary_interior_dualEdges R S A j
  | some i =>
      cases j with
      | none => exact (disjoint_boundary_interior_dualEdges R S A i).symm
      | some j =>
          apply disjoint_interior_dualEdges R S A
          intro h
          exact hij (congrArg some h)
end SquareMaximality.Dual
