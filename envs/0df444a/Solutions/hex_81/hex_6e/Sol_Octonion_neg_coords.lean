-- Prove2me | solution 1 for Octonion.neg_coords
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:33:41.222063+00:00
-- url     : https://prove2.me/submissions/683869dd-e6f1-46f9-8ce9-d1f0391919f6

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions

set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion
namespace Octonion
theorem _root_.solution (a : Octonion) (i : Fin 8) : (-a).coords i = -(a.coords i) := rfl
end Octonion
