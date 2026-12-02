-- Prove2me | solution 1 for SquareMaximality.Dual.ambientLabelOfFaceStarEdge_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:36:31.926628+00:00
-- url     : https://prove2.me/submissions/b0f7900f-153c-4dfa-8d51-c915dc0f798c

import Definitions.hex_de.hex_ff.Def_SquareMaximality_Dual_InteriorFactor
import Definitions.hex_fc.hex_dc.Def_SquareMaximality_Dual_Components
import Definitions.hex_b2.hex_69.Def_SquareMaximality_Multigraph_ContractionTrees
import Definitions.hex_a5.hex_b5.Def_SquareMaximality_Boundary_Cellulation
import Definitions.hex_f7.hex_78.Def_SquareMaximality_Dual_InteriorTapp

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Dual
open Multigraph
namespace SquareMaximality.Dual
theorem _root_.solution
    {R S : ℕ} {A : Finset Point}
    {i : Fin (Boundary.canonicalInteriorCount R S A)}
    (T : InteriorFaceStarTree R S A i) :
    Function.Injective (ambientLabelOfFaceStarEdge T) := by
  intro p q hpq
  apply Subtype.ext
  apply Sym2.map.injective (boundedDualCoreToDualVertex
    (canonicalInteriorPrimal R S A i)).injective
  rw [← ambientLabelOfFaceStarEdge_ends T p,
    ← ambientLabelOfFaceStarEdge_ends T q, hpq]
end SquareMaximality.Dual
