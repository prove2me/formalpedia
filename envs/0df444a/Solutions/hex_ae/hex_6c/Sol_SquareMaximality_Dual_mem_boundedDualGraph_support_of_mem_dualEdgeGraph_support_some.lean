-- Prove2me | solution 1 for SquareMaximality.Dual.mem_boundedDualGraph_support_of_mem_dualEdgeGraph_support_some
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:59:11.607771+00:00
-- url     : https://prove2.me/submissions/13b35549-09fd-4513-9305-2e951087ee62

import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_18.hex_66.Def_SquareMaximality_Dual_ForestProduct
import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp
import Definitions.hex_cf.hex_ae.Def_SquareMaximality_Dual_RectangleTransferCurrent
import Definitions.hex_82.hex_34.Def_SquareMaximality_Dual_ForestEventsConstruction

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
noncomputable section
namespace SquareMaximality.Dual
theorem _root_.solution
    (R S : ℕ) (A : Finset Point)
    (i : Fin (Boundary.canonicalInteriorCount R S A))
    (f : BoundedFace (R + 1) (S + 1))
    (hf : some f ∈
      (dualEdgeGraph (canonicalInteriorPrimal R S A i)).support) :
    f ∈ (boundedDualGraph (canonicalInteriorPrimal R S A i)).support := by
  rw [SimpleGraph.mem_support] at hf ⊢
  rcases hf with ⟨v, hfv⟩
  cases v with
  | none =>
      exact False.elim
        (dualEdgeGraph_not_adj_none_of_not_perimeter
          (fun _ hp => canonicalInteriorPrimal_not_perimeter hp)
          (some f) hfv.symm)
  | some g => exact ⟨g, hfv⟩
end SquareMaximality.Dual
