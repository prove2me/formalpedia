-- Prove2me | solution 1 for Nikodym.LowerBound.scaleQuotEquiv_mk
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T21:23:22.643835+00:00
-- url     : https://prove2.me/submissions/f330779b-0ae6-47cd-901b-c27291e77300

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm

set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
namespace Nikodym.LowerBound
theorem _root_.solution (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (u : Kˣ)
    (G : MvPolynomial (Fin n) K) :
    scaleQuotEquiv hJh u (Ideal.Quotient.mk J G) = Ideal.Quotient.mk J (scaleEquiv u G) :=
  rfl
end Nikodym.LowerBound
