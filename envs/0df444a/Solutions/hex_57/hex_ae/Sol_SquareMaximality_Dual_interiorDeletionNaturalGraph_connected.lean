-- Prove2me | solution 1 for SquareMaximality.Dual.interiorDeletionNaturalGraph_connected
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:35:58.417303+00:00
-- url     : https://prove2.me/submissions/d371b545-93b0-4d2e-9fac-0ebbdeb806a9

import Definitions.hex_de.hex_ff.Def_SquareMaximality_Dual_InteriorFactor
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_a5.hex_b5.Def_SquareMaximality_Boundary_Cellulation
import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Theorems.hex_2b.hex_98.Thm_SquareMaximality_Dual_interiorDeletionNatural_reaches_core
import Theorems.hex_2c.hex_2d.Thm_SquareMaximality_IsRectHull_nonempty


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
namespace SquareMaximality.Dual
theorem _root_.solution
    {R S : ℕ} {A : Finset Point}
    (hHull : IsRectHull A 0 0 (R + 1) (S + 1))
    (hconn : (inducedGrid A).Connected)
    (i : Fin (Boundary.canonicalInteriorCount R S A)) :
    (interiorDeletionNaturalGraph R S A i).Connected := by
  have hcore := Boundary.encodedOccupiedCore_connected hHull hconn
  letI : Nonempty (InteriorDeletionNaturalVertex R S A i) :=
    hcore.nonempty.map (coreToInteriorDeletion R S A i)
  refine { preconnected := ?_ }
  intro p q
  rcases interiorDeletionNatural_reaches_core hHull hconn i p with ⟨cp, hp⟩
  rcases interiorDeletionNatural_reaches_core hHull hconn i q with ⟨cq, hq⟩
  have hmiddle : (interiorDeletionNaturalGraph R S A i).Reachable
      (coreToInteriorDeletion R S A i cp)
      (coreToInteriorDeletion R S A i cq) :=
    (hcore cp cq).map (coreToInteriorDeletionHom R S A i)
  exact hp.trans (hmiddle.trans hq.symm)
end SquareMaximality.Dual
