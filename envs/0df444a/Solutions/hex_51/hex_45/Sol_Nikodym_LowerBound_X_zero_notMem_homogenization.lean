-- Prove2me | solution 1 for Nikodym.LowerBound.X_zero_notMem_homogenization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:46:05.199537+00:00
-- url     : https://prove2.me/submissions/d56685d7-44aa-4210-9a8c-3ebc4b2245d0

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Theorems.hex_ed.hex_54.Thm_Nikodym_LowerBound_mem_homogenization_iff

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K))
variable {I}
variable (I)
namespace Nikodym.LowerBound
theorem _root_.solution (hI : I ≠ ⊤) : X 0 ∉ homogenization I := by
  rw [mem_homogenization_iff (isHomogeneous_X K 0), dehom_X_zero]
  exact fun h ↦ hI ((Ideal.eq_top_iff_one I).mpr h)
end Nikodym.LowerBound
