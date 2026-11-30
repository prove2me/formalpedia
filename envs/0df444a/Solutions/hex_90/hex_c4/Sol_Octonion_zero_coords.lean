-- Prove2me | solution 1 for Octonion.zero_coords
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:33:19.40497+00:00
-- url     : https://prove2.me/submissions/50d12d67-a372-4f58-a2fd-38fd5a90a12f

import Mathlib.Data.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.NormNum
import Definitions.hex_4e.hex_78.Def_CompositionAlgebras_Octonions

set_option autoImplicit true
set_option linter.style.longLine false
noncomputable section
open Octonion
namespace Octonion
theorem _root_.solution (i : Fin 8) : (0 : Octonion).coords i = 0 := rfl
end Octonion
