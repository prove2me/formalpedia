-- Prove2me | solution 1 for Nikodym.LowerBound.homogenizeTo_mem_homogenization_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T17:54:38.224919+00:00
-- url     : https://prove2.me/submissions/6f0ab2c6-9269-4b6c-bc0d-ddecb858b6eb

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
namespace Nikodym.LowerBound
theorem _root_.solution {t : ℕ} {F : MvPolynomial (Fin d) K}
    (hF : F.totalDegree ≤ t) (I : Ideal (MvPolynomial (Fin d) K)) :
    homogenizeTo t F ∈ homogenization I ↔ F ∈ I := by
  rw [mem_homogenization_iff (isHomogeneous_homogenizeTo hF), dehom_homogenizeTo]
end Nikodym.LowerBound
