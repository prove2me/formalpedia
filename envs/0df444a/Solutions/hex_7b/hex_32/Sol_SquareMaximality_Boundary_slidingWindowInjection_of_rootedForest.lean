-- Prove2me | solution 1 for SquareMaximality.Boundary.slidingWindowInjection_of_rootedForest
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T09:17:16.381949+00:00
-- url     : https://prove2.me/submissions/6c4c23ac-f9ec-488c-bc71-3edf9a569f4a

import Definitions.hex_a9.hex_05.Def_SquareMaximality_Boundary_Windows2D
import Definitions.hex_80.hex_50.Def_SquareMaximality_Boundary_SlidingInjection

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.Boundary
open Windows
namespace SquareMaximality.Boundary
theorem _root_.solution {R S p : ℕ} {V : Finset LatticePoint}
    (F : BoundaryRootedRunForest R S V) :
    SlidingWindowInjection R S p V :=
  ⟨slidingWindowEmbedding F⟩
end SquareMaximality.Boundary
