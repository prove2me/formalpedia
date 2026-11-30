-- Prove2me | solution 1 for GlobalTheory.Col.NormCoeff.smapEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:40:20.05345+00:00
-- url     : https://prove2.me/submissions/0169f8e8-42f6-420a-b354-c946428c6d71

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
namespace GlobalTheory.Col.NormCoeff
theorem _root_.solution (σ : R ≃+* R) (h : PowerSeries R) : smapEquiv σ h = smap σ h := rfl
end GlobalTheory.Col.NormCoeff
