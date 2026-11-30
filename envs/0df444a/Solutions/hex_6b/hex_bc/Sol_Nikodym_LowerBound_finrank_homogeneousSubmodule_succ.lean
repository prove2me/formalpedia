-- Prove2me | solution 1 for Nikodym.LowerBound.finrank_homogeneousSubmodule_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T02:20:12.828129+00:00
-- url     : https://prove2.me/submissions/2de5a5a4-295f-47a2-9afc-757e53c66ff0

import Definitions.hex_97.hex_42.Def_Nikodym_LowerBound_Algebra_FreeFiber
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Definitions.hex_39.hex_c7.Def_Nikodym_LowerBound_Algebra_Homogenization
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_0f.hex_ee.Def_Nikodym_LowerBound_Hilbert_DegreeUpper
import Theorems.hex_cd.hex_50.Thm_Nikodym_LowerBound_finrank_restrictTotalDegree


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {k : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (j : ℕ) :
    Module.finrank K (homogeneousSubmodule (Fin (k + 1)) K j) = (j + k).choose k := by
  rw [(dehomEquiv j).finrank_eq, finrank_restrictTotalDegree]
end Nikodym.LowerBound
