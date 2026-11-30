-- Prove2me | solution 1 for Nikodym.LowerBound.map_dehom_homogenization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:57:49.275441+00:00
-- url     : https://prove2.me/submissions/f745a532-84da-4e63-bd73-2f0c0ab13509

import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas
import Definitions.hex_c8.hex_82.Def_Nikodym_LowerBound_Algebra_Dimension
import Definitions.hex_a3.hex_fe.Def_Nikodym_LowerBound_Algebra_Interface
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Theorems.hex_21.hex_57.Thm_Nikodym_LowerBound_homogenization_le_comap
import Theorems.hex_b9.hex_95.Thm_Nikodym_LowerBound_homogenizeTo_mem_homogenization

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {d : ℕ}
variable (I : Ideal (MvPolynomial (Fin d) K))
variable {I}
variable (I)
namespace Nikodym.LowerBound
theorem _root_.solution : (homogenization I).map dehom = I := by
  apply le_antisymm
  · exact Ideal.map_le_iff_le_comap.mpr (homogenization_le_comap I)
  · intro F hF
    have h := Ideal.mem_map_of_mem dehom (homogenizeTo_mem_homogenization I hF)
    rwa [dehom_homogenizeTo] at h
end Nikodym.LowerBound
