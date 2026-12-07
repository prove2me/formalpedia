-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfIntPR.w_im_inv_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:06:51.691873+00:00
-- url     : https://prove2.me/submissions/3ac8438e-bca5-44d5-afe9-38f8f108f1e4

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_6e.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormZInvLe
import Theorems.hex_b5.hex_74.Thm_GlobalTheory_CompanionTheory_HalfIntPR_w_im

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
theorem _root_.solution (z : ℍ) : (-1 / (z : ℂ)).im⁻¹ ≤ Ht z := by
  have hy := z.im_pos
  rw [w_im, inv_div]
  unfold Ht
  gcongr
  linarith
end GlobalTheory.CompanionTheory.HalfIntPR
