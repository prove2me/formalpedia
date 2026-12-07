-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_HalfIntPR_normSq_pos__a62d00773dab
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:02:56.688975+00:00
-- url     : https://prove2.me/submissions/5a9d5406-7664-410d-b435-443859a6db75

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_6e.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormZInvLe

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfIntPR
open Complex
open UpperHalfPlane hiding I
namespace GlobalTheory.CompanionTheory.HalfIntPR
theorem _root_.solution (z : ℍ) : 0 < ‖(z : ℂ)‖ ^ 2 := by
  have : (z : ℂ) ≠ 0 := z.ne_zero
  positivity
end GlobalTheory.CompanionTheory.HalfIntPR
