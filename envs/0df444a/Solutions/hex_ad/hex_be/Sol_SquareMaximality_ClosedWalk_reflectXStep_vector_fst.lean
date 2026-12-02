-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.reflectXStep_vector_fst
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:30:47.414772+00:00
-- url     : https://prove2.me/submissions/5a9d0139-2e7a-4220-9178-58c5664ac364

import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (d : Step) :
    (reflectXStep d).vector.1 = -d.vector.1 := by
  cases d <;> rfl
end SquareMaximality.ClosedWalk
