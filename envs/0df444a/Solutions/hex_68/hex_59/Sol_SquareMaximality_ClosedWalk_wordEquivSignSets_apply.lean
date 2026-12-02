-- Prove2me | solution 1 for SquareMaximality.ClosedWalk.wordEquivSignSets_apply
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T11:18:16.562058+00:00
-- url     : https://prove2.me/submissions/e301edd0-12b8-41fa-bd0e-9741e18a8a6e

import Mathlib
import Definitions.hex_d8.hex_38.Def_SquareMaximality_ClosedWalk_Basic

set_option autoImplicit true
set_option autoImplicit false
open SquareMaximality
open SquareMaximality.ClosedWalk
namespace SquareMaximality.ClosedWalk
theorem _root_.solution (n : ℕ) (ω : Word n) :
    wordEquivSignSets n ω = (firstSignSet ω, secondSignSet ω) := rfl
end SquareMaximality.ClosedWalk
