-- Prove2me | solution 2 for Nikodym.LowerBound.scaleQuotEquiv_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:35:20.544106+00:00
-- url     : https://prove2.me/submissions/819163a5-1035-4652-9afc-4ecfa0f67024

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {n s : ℕ} {J : Ideal (MvPolynomial (Fin n) K)}
  {y : Fin s → MvPolynomial (Fin n) K}
theorem solution (hJh : J.IsHomogeneous (homogeneousSubmodule (Fin n) K)) (u : Kˣ)
    (G : MvPolynomial (Fin n) K) :
    scaleQuotEquiv hJh u (Ideal.Quotient.mk J G) = Ideal.Quotient.mk J (scaleEquiv u G) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
