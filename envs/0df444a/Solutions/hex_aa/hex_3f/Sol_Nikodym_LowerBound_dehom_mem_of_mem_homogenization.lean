-- Prove2me | solution 1 for Nikodym.LowerBound.dehom_mem_of_mem_homogenization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:51:06.752574+00:00
-- url     : https://prove2.me/submissions/a2bd93f0-bca3-4f55-b63a-a576605ecf92

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Theorems.hex_21.hex_57.Thm_Nikodym_LowerBound_homogenization_le_comap

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K))
namespace Nikodym.LowerBound
theorem _root_.solution {G : MvPolynomial (Fin (d + 1)) K}
    (hG : G ∈ homogenization I) : dehom G ∈ I :=
  homogenization_le_comap I hG
end Nikodym.LowerBound
