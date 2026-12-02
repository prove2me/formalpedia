-- Prove2me | solution 1 for SquareMaximality.Boundary.walkMinY_le_walkMaxY
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:39:38.20607+00:00
-- url     : https://prove2.me/submissions/04ac75b1-95c0-40ca-8b51-45d55374c1b1

import Definitions.hex_81.hex_f5.Def_SquareMaximality_Boundary_Faces
import Definitions.hex_ea.hex_c8.Def_SquareMaximality_Boundary_KingRuns
import Definitions.hex_eb.hex_55.Def_SquareMaximality_ClosedWalk_All
import Definitions.hex_d6.hex_fd.Def_SquareMaximality_Boundary_WalkCharging

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
open ClosedWalk
namespace SquareMaximality.Boundary
theorem _root_.solution {n : ℕ} (ω : Word n) : walkMinY ω ≤ walkMaxY ω :=
  Finset.min'_le_max' _ _
end SquareMaximality.Boundary
