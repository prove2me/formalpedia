-- Prove2me | solution 1 for SquareMaximality.Boundary.card_markedFaces_encodedBoundaryVacancies_of_euler
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:34:10.190299+00:00
-- url     : https://prove2.me/submissions/4ed96b57-b1c1-4961-ab22-9e55b733ef0c

import Definitions.hex_01.hex_47.Def_SquareMaximality_Boundary_MarkedCount
import Definitions.hex_a5.hex_b5.Def_SquareMaximality_Boundary_Cellulation
import Theorems.hex_1d.hex_44.Thm_SquareMaximality_Boundary_card_markedFaces_encodedBoundaryVacancies_of_cellulation


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Multigraph
noncomputable section
namespace SquareMaximality.Boundary
theorem _root_.solution
    {R S : ℕ} {A : Finset Point}
    (hHull : IsRectHull A 0 0 (R + 1) (S + 1))
    (hconn : (inducedGrid A).Connected)
    (heuler : EncodedBoundaryEulerIdentity R S A) :
    (markedFaces R S
      (boundaryVacancies R S (encodedVacancies R S A))).card =
      (boundaryVacancies R S (encodedVacancies R S A)).card +
        horizontalInternalRunCount R S
          (boundaryVacancies R S (encodedVacancies R S A)) +
        verticalInternalRunCount R S
          (boundaryVacancies R S (encodedVacancies R S A)) :=
  card_markedFaces_encodedBoundaryVacancies_of_cellulation hHull hconn
    (gridCellulationCertificate_encodedBoundaryVacancies_of_euler
      hHull hconn heuler)
end SquareMaximality.Boundary
