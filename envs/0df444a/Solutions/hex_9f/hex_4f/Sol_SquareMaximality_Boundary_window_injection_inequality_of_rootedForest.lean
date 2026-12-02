-- Prove2me | solution 1 for SquareMaximality.Boundary.window_injection_inequality_of_rootedForest
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:34:54.149782+00:00
-- url     : https://prove2.me/submissions/a70dc951-0a97-49be-86ab-ba03101fe0c8

import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Definitions.hex_80.hex_50.Def_SquareMaximality_Boundary_SlidingInjection
import Theorems.hex_7b.hex_32.Thm_SquareMaximality_Boundary_slidingWindowInjection_of_rootedForest
import Theorems.hex_d4.hex_e5.Thm_SquareMaximality_Boundary_window_injection_inequality


set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
namespace SquareMaximality.Boundary
theorem _root_.solution {R S p : ℕ}
    {V : Finset LatticePoint} (F : BoundaryRootedRunForest R S V) :
    (∑ x ∈ validWindowStarts R p,
        (internalRunStarts S (horizontalSection R S p V x)).card) ≤
      verticalInternalRunCount R S V :=
  window_injection_inequality R S p V (slidingWindowInjection_of_rootedForest F)
end SquareMaximality.Boundary
