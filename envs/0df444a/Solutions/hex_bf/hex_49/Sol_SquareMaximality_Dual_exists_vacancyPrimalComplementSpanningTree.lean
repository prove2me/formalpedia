-- Prove2me | solution 1 for SquareMaximality.Dual.exists_vacancyPrimalComplementSpanningTree
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T12:00:58.43219+00:00
-- url     : https://prove2.me/submissions/1d73ee0b-a4db-4b2f-8259-d30e15e0b1c7

import Definitions.hex_ff.hex_15.Def_SquareMaximality_Dual_BoundaryDeterminants
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_33.hex_d7.Def_SquareMaximality_Boundary_Euler
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Theorems.hex_5e.hex_24.Thm_SquareMaximality_Dual_vacancyPrimalComplementGraph_connected
import Theorems.hex_2b.hex_16.Thm_SquareMaximality_Dual_vacancyPrimalComplementGraph_le

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
noncomputable section
attribute [local instance] SquareMaximality.Dual.planarComplementContractedVertexFintype
namespace SquareMaximality.Dual
theorem _root_.solution
    {R S : ℕ} (hR : 1 ≤ R) (hS : 1 ≤ S)
    {X : Finset (Fin (R + 1) × Fin (S + 1))} {D : Finset Point}
    (hD : D ⊆ rectangle 0 0 (R + 1) (S + 1))
    (hdelete : ∀ p : Fin (R + 1) × Fin (S + 1),
      p ∈ X ↔ Boundary.ofNatPoint (finPoint p) ∉ D)
    (hconn : (inducedGrid D).Connected)
    (T : ((rectangleDual (R + 1) (S + 1)).contract
      (vacancyDualEdges X)).SpanningTree) :
    ∃ U : SimpleSpanningTreeType (inducedGrid D),
      U.1 ≤ vacancyPrimalComplementGraph hR hS hD hdelete T := by
  obtain ⟨U, hUK, hUtree⟩ :=
    (vacancyPrimalComplementGraph_connected
      hR hS hD hdelete hconn T).exists_isTree_le
  exact ⟨⟨U, hUK.trans
    (vacancyPrimalComplementGraph_le hR hS hD hdelete T), hUtree⟩, hUK⟩
end SquareMaximality.Dual
