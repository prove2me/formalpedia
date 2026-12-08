-- Prove2me | solution 3 for LateralTheory.E.AICExtPf.stepHom_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:38:27.00701+00:00
-- url     : https://prove2.me/submissions/3065286f-6637-4dd2-b106-942d6fa21bd4

import Mathlib
import Definitions.hex_14.hex_d0.Def_Development_EtaleCohomology_EtaleSheaves_AdjoinRootExtension_AdjoinRootOfInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.AICExtPf
universe u
variable (R : Type u) [CommRing R]
theorem solution : stepHom R = (Ideal.Quotient.mk (stepIdeal R)).comp MvPolynomial.C := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold stepHom; try unfold Ideal.Quotient.mk; try unfold stepIdeal; first | rfl | ring | abel | norm_num | simp_all | grind)
