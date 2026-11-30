-- Prove2me | solution 1 for Nikodym.LowerBound.isHomogeneousElem_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T05:42:12.316319+00:00
-- url     : https://prove2.me/submissions/782c818b-1d29-403b-a9e4-398c1a397adb

import Definitions.hex_82.hex_b4.Def_Nikodym_LowerBound_Algebra_LinearNormalization
import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
variable {K : Type*} [Field K] {n : ℕ}
namespace Nikodym.LowerBound
theorem _root_.solution (J : Ideal (MvPolynomial (Fin n) K)) (e : ℕ) :
    IsHomogeneousElem J 0 e :=
  ⟨0, MvPolynomial.isHomogeneous_zero _ _ _, map_zero _⟩
end Nikodym.LowerBound
