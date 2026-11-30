-- Prove2me | solution 1 for Nikodym.LowerBound.exists_eval_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:18:42.899129+00:00
-- url     : https://prove2.me/submissions/c3f94c72-2248-4dda-9be2-9672a5f2645f

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {k : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution [Infinite K] {g : MvPolynomial (Fin k) K} (hg : g ≠ 0) :
    ∃ a : Fin k → K, eval a g ≠ 0 := by
  by_contra h
  refine hg (MvPolynomial.funext fun a ↦ ?_)
  rw [map_zero]
  by_contra ha
  exact h ⟨a, ha⟩
end Nikodym.LowerBound
