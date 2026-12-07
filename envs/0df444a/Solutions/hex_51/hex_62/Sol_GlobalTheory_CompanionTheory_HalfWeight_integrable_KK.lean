-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfWeight.integrable_KK
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:28.938727+00:00
-- url     : https://prove2.me/submissions/cc0a90d7-170f-459e-93d1-ea9ae6dc6c02

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_f6.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnPhi
import Theorems.hex_50.hex_7d.Thm_GlobalTheory_CompanionTheory_HalfWeight_integrable_maj
import Theorems.hex_8c.hex_ef.Thm_GlobalTheory_CompanionTheory_HalfWeight_norm_KK
import Theorems.hex_8e.hex_b6.Thm_GlobalTheory_CompanionTheory_HalfWeight_continuous_KK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Complex Filter Topology
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeight
namespace GlobalTheory.CompanionTheory.HalfWeight
theorem _root_.solution (a b : ℝ) {s : ℂ} (h : 1 < s.re + a + b) :
    Integrable fun t => KK (s / 2 + a) (s / 2 + b) 1 t :=
  (integrable_maj h).mono' (continuous_KK _ _).aestronglyMeasurable
    (Eventually.of_forall fun t => (norm_KK a b s t).le)
end GlobalTheory.CompanionTheory.HalfWeight
