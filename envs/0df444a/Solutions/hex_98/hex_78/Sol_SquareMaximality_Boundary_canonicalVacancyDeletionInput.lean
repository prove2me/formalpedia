-- Prove2me | solution 1 for SquareMaximality.Boundary.canonicalVacancyDeletionInput
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T15:16:08.670264+00:00
-- url     : https://prove2.me/submissions/d3f32384-f26e-45a4-a768-05c5831db596

import Definitions.hex_cc.hex_42.Def_SquareMaximality_Boundary_Completion
import Definitions.hex_82.hex_34.Def_SquareMaximality_Dual_ForestEventsConstruction
import Definitions.hex_83.hex_99.Def_SquareMaximality_Dual_PlanarComplement
import Definitions.hex_2e.hex_c0.Def_SquareMaximality_Dual_CanonicalVacancyDeletion
import Definitions.hex_b8.hex_b7.Def_SquareMaximality_Dual_TappRayleigh
import Definitions.hex_0a.hex_74.Def_SquareMaximality_ClosedWalk_EntropySeries
import Definitions.hex_f9.hex_7b.Def_SquareMaximality_Boundary_MatrixTreeCompletion

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
namespace SquareMaximality.Boundary
theorem _root_.solution : CanonicalVacancyDeletionInput := by
  intro A R S hR hS hconn hHull
  exact ⟨Dual.canonicalVacancyDeletionTreeEquivs hR hS hHull hconn⟩
end SquareMaximality.Boundary
