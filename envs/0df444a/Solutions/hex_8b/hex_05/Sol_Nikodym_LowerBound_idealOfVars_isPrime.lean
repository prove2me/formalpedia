-- Prove2me | solution 1 for Nikodym.LowerBound.idealOfVars_isPrime
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:19:42.796634+00:00
-- url     : https://prove2.me/submissions/3370a714-9de0-433b-9781-4fd0bf089c8d

import Definitions.hex_a1.hex_d5.Def_Nikodym_LowerBound_Algebra_DimensionExtra
import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Theorems.hex_02.hex_5a.Thm_Nikodym_LowerBound_idealOfVars_isMaximal


set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Ideal
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution : (idealOfVars (Fin n) K).IsPrime :=
  idealOfVars_isMaximal.isPrime
end Nikodym.LowerBound
