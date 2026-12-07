-- Prove2me | solution 2 for GlobalTheory.Col.NormCoeff.smapEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:34:56.658834+00:00
-- url     : https://prove2.me/submissions/98b23a37-bbe8-40e2-944f-5132f09dba4a

import Mathlib
import Definitions.hex_c2.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CyclotomicDvdExpandOfCoprime
import Definitions.hex_20.hex_57.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ColemanNormOperatorPowerSeriesCoeffAutMapComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Col PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.Col GlobalTheory.Col.NormCoeff
variable {R : Type} [CommRing R]
theorem solution (σ : R ≃+* R) (h : PowerSeries R) : smapEquiv σ h = smap σ h := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
