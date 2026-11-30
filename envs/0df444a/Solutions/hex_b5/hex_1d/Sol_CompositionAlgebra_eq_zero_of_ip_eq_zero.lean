-- Prove2me | solution 1 for CompositionAlgebra.eq_zero_of_ip_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:24:25.913229+00:00
-- url     : https://prove2.me/submissions/5c5dd2e5-fb5e-4be7-a0f0-5deb999603be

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
theorem _root_.solution {v : C} (h : ∀ z, ip v z = 0) : v = 0 := by
  by_contra hv
  exact absurd (h v) (ne_of_gt (B_pos v hv))
end CompositionAlgebra
