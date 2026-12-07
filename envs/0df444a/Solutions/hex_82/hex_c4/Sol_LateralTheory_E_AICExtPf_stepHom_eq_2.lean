-- Prove2me | solution 2 for LateralTheory.E.AICExtPf.stepHom_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:33:24.33778+00:00
-- url     : https://prove2.me/submissions/b6d5810f-4431-40c3-99b6-eea229d23efe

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
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
