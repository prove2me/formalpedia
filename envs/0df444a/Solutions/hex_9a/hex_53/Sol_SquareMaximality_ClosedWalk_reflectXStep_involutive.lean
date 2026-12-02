-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.reflectXStep_involutive
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:30:46.804977+00:00
-- url     : https://prove2.me/submissions/d923306a-3584-4178-9690-530310bf486c

import Definitions.hex_4f.hex_f0.Def_SquareMaximality_ClosedWalk_Span
import Definitions.hex_5b.hex_4b.Def_SquareMaximality_ClosedWalk_PlaneReflection

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution : Function.Involutive reflectXStep := by
  intro d
  cases d <;> rfl
end SquareMaximality.ClosedWalk
