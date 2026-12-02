-- Prove2me | solution 1 for SquareMaximality.Dual.rectangleDual_edgeMultiplicity_some_some
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:50:03.415191+00:00
-- url     : https://prove2.me/submissions/7acf19c1-3f2a-4d83-87c3-970e5c1b7538

import Definitions.hex_7a.hex_a8.Def_SquareMaximality_Boundary_DeterminantSeries
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_ee.hex_0a.Def_SquareMaximality_Inputs_MatrixTree
import Definitions.hex_dd.hex_34.Def_SquareMaximality_Multigraph_Contraction
import Definitions.hex_ff.hex_15.Def_SquareMaximality_Dual_BoundaryDeterminants
import Theorems.hex_ba.hex_6c.Thm_SquareMaximality_Dual_rectangleDual_exists_isLink_some_some_iff
import Theorems.hex_9a.hex_00.Thm_SquareMaximality_Dual_rectangleDual_linkEdge_some_some_subsingleton

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
open Multigraph.LabeledMultigraph
namespace SquareMaximality.Dual
theorem _root_.solution
    {r s : ℕ} (f g : BoundedFace r s) :
    (rectangleDual r s).edgeMultiplicity (some f) (some g) =
      if Boundary.natManhattanDist (f.1.1, f.2.1) (g.1.1, g.2.1) = 1
      then 1 else 0 := by
  classical
  by_cases hdist :
      Boundary.natManhattanDist (f.1.1, f.2.1) (g.1.1, g.2.1) = 1
  · rw [if_pos hdist]
    letI : Subsingleton
        ((rectangleDual r s).LinkEdge (some f) (some g)) :=
      rectangleDual_linkEdge_some_some_subsingleton f g
    haveI : Nonempty ((rectangleDual r s).LinkEdge (some f) (some g)) := by
      rcases (rectangleDual_exists_isLink_some_some_iff f g).2 hdist with ⟨e, he⟩
      exact ⟨⟨e, he⟩⟩
    exact Nat.card_unique
  · rw [if_neg hdist]
    apply Finite.card_eq_zero_iff.mpr
    constructor
    intro e
    exact hdist ((rectangleDual_exists_isLink_some_some_iff f g).1 ⟨e.1, e.2⟩)
end SquareMaximality.Dual
