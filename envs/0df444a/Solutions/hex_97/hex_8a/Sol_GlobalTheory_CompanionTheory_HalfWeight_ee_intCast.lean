-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfWeight.ee_intCast
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:01:47.098754+00:00
-- url     : https://prove2.me/submissions/7cfc315f-dc6c-42c9-bfcb-ec5b2667659a

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_90.hex_8f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RootOfUnityCharacterPeriodic

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HalfWeight
open Finset
namespace GlobalTheory.CompanionTheory.HalfWeight
theorem _root_.solution (k : ℤ) : ee (k : ℂ) = 1 := by
  unfold ee
  rw [← Complex.exp_int_mul_two_pi_mul_I k]
  ring_nf
end GlobalTheory.CompanionTheory.HalfWeight
