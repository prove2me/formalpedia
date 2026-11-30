-- Prove2me | solution 1 for Nikodym.LowerBound.homogenization_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:59:35.683562+00:00
-- url     : https://prove2.me/submissions/b4a93146-165f-42ba-a252-4a7cc2788977

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Theorems.hex_74.hex_0d.Thm_Nikodym_LowerBound_map_dehom_homogenization

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K))
variable {I}
variable (I)
namespace Nikodym.LowerBound
theorem _root_.solution : Function.Injective (homogenization (K := K) (d := d)) := by
  intro I J h
  rw [← map_dehom_homogenization I, ← map_dehom_homogenization J, h]
end Nikodym.LowerBound
