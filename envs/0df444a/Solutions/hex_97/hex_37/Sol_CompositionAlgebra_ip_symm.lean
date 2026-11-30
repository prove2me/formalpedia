-- Prove2me | solution 1 for CompositionAlgebra.ip_symm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T23:57:38.972556+00:00
-- url     : https://prove2.me/submissions/a2226278-41ff-4fbc-93ab-2f7a21cf1089

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Definitions.hex_f0.hex_68.Def_CompositionAlgebras_Composition_Defs

set_option autoImplicit true
set_option linter.style.longLine false
universe u
open CompositionAlgebra
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C]
namespace CompositionAlgebra
theorem _root_.solution (x y : C) : ip x y = ip y x := B_symm x y
end CompositionAlgebra
