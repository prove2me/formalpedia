-- Prove2me | solution 3 for Nikodym.LowerBound.scaleQuotEquiv_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T19:23:09.264488+00:00
-- url     : https://prove2.me/submissions/7ccf2968-1f58-408c-a767-3454fbb8b455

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
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold scaleQuotEquiv; try unfold Ideal.Quotient.mk; try unfold scaleEquiv; first | rfl | omega | ring | norm_num | simp_all | grind)
