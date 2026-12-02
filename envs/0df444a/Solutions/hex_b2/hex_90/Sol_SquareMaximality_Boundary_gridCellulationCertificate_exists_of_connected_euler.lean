-- Prove2me | solution 1 for SquareMaximality.Boundary.gridCellulationCertificate_exists_of_connected_euler
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:34:06.85405+00:00
-- url     : https://prove2.me/submissions/d2fde8d4-88d1-49b6-bfe2-6ecbb9368c1a

import Definitions.hex_01.hex_47.Def_SquareMaximality_Boundary_MarkedCount
import Definitions.hex_a5.hex_b5.Def_SquareMaximality_Boundary_Cellulation

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Multigraph
noncomputable section
namespace SquareMaximality.Boundary
theorem _root_.solution
    {R S : ℕ} {V : Finset LatticePoint}
    (hconn : (occupiedGridMultigraph R S V).Connected)
    (heuler :
      (occupiedVertices R S V).card + (unmarkedFaces R S V).card =
        (horizontalOccupiedEdges R S V).card +
          (verticalOccupiedEdges R S V).card + 1) :
    Nonempty (GridCellulationCertificate R S V) :=
  ⟨gridCellulationCertificateOfConnectedEuler hconn heuler⟩
end SquareMaximality.Boundary
