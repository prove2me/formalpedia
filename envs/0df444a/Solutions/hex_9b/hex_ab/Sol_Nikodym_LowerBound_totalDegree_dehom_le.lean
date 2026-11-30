-- Prove2me | solution 1 for Nikodym.LowerBound.totalDegree_dehom_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:18:45.926135+00:00
-- url     : https://prove2.me/submissions/f6c53d27-4fa4-40b8-b80f-f6579ca383e2

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
import Theorems.hex_2b.hex_fa.Thm_Nikodym_LowerBound_mem_restrictTotalDegree_iff


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {k : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution {m : ℕ} {s : MvPolynomial (Fin (k + 1)) K}
    (hs : s.IsHomogeneous m) : (dehom s).totalDegree ≤ m :=
  mem_restrictTotalDegree_iff.mp (dehom_mem_restrictTotalDegree hs)
end Nikodym.LowerBound
