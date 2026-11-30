-- Prove2me | solution 1 for Nikodym.LowerBound.homogeneousComponent_mul_of_isHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:55:35.786244+00:00
-- url     : https://prove2.me/submissions/dd080c83-dffd-4135-b95f-52a1eaa1da9a

import Definitions.hex_64.hex_90.Def_Nikodym_LowerBound_Hilbert_Defs
import Definitions.hex_b4.hex_16.Def_Nikodym_LowerBound_Jets_Defs
import Definitions.hex_df.hex_46.Def_Nikodym_LowerBound_Algebra_GradedLemmas

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial Module
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
namespace Nikodym.LowerBound
theorem _root_.solution {F : MvPolynomial σ K} {m : ℕ}
    (hF : F.IsHomogeneous m) (n : ℕ) (G : MvPolynomial σ K) :
    homogeneousComponent (m + n) (F * G) = F * homogeneousComponent n G := by
  induction G using MvPolynomial.induction_on' with
  | monomial d c =>
    rw [homogeneousComponent_of_mem (hF.mul (isHomogeneous_monomial c rfl)),
      homogeneousComponent_of_mem (isHomogeneous_monomial c rfl)]
    by_cases h : n = d.degree
    · rw [if_pos h, if_pos (by rw [h])]
    · rw [if_neg h, if_neg (by omega), mul_zero]
  | add p q hp hq =>
    rw [mul_add, map_add, map_add, hp, hq, mul_add]
end Nikodym.LowerBound
