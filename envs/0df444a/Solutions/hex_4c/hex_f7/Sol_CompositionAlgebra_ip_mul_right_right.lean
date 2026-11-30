-- Prove2me | solution 1 for CompositionAlgebra.ip_mul_right_right
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T01:58:23.826485+00:00
-- url     : https://prove2.me/submissions/eaf8db22-1be5-4867-bf73-b39ecc0fed30

import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Definitions.hex_f0.hex_68.Def_CompositionAlgebras_Composition_Defs
import Theorems.hex_0a.hex_fd.Thm_CompositionAlgebra_nf_add
import Theorems.hex_89.hex_b8.Thm_CompositionAlgebra_comp

set_option autoImplicit true
set_option linter.style.longLine false
universe u
open CompositionAlgebra
variable {C : Type u} [NonAssocRing C] [Module ℝ C]
  [IsScalarTower ℝ C C] [SMulCommClass ℝ C C] [CompositionAlgebra C]
namespace CompositionAlgebra
theorem _root_.solution (x y z : C) : ip (x * z) (y * z) = ip x y * nf z := by
  have h := comp (x + y) z
  rw [add_mul, nf_add, nf_add, comp, comp] at h
  linarith
end CompositionAlgebra
