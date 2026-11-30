-- Prove2me | solution 1 for LateralTheory.E.AICExtPf.stepHom_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:45:39.223802+00:00
-- url     : https://prove2.me/submissions/4568b31d-e781-4cf9-b70d-b9e34910dac2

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
namespace LateralTheory.E.AICExtPf
theorem _root_.solution : stepHom R = (Ideal.Quotient.mk (stepIdeal R)).comp MvPolynomial.C := rfl
end LateralTheory.E.AICExtPf
