-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfWeight.norm_integrand
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:08:02.870332+00:00
-- url     : https://prove2.me/submissions/9a46f748-4dba-4948-84a1-06fec80b96ff

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_e3.hex_12.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_FderivIntegralApplyOfHolomorphicOfDominated
import Definitions.hex_f6.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnPhi
import Theorems.hex_8c.hex_ef.Thm_GlobalTheory_CompanionTheory_HalfWeight_norm_KK
import Theorems.hex_14.hex_fc.Thm_GlobalTheory_CompanionTheory_HalfWeight_norm_ee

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
theorem _root_.solution (a b : ℝ) (s : ℂ) (ξ t : ℝ) :
    ‖KK (s / 2 + a) (s / 2 + b) 1 t * ee (-((ξ : ℂ) * t))‖ = maj (s.re + a + b) t := by
  rw [norm_mul, norm_KK, norm_ee, mul_one]
end GlobalTheory.CompanionTheory.HalfWeight
