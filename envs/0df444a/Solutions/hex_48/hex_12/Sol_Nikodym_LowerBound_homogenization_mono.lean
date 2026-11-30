-- Prove2me | solution 1 for Nikodym.LowerBound.homogenization_mono
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:57:24.938151+00:00
-- url     : https://prove2.me/submissions/11599ea4-208c-43af-ab67-5c84c3f3f261

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K))
variable {I}
variable (I)
namespace Nikodym.LowerBound
theorem _root_.solution : Monotone (homogenization (K := K) (d := d)) := fun _ _ h ↦
  Ideal.homogeneousCore_mono _ (Ideal.comap_mono h)
end Nikodym.LowerBound
