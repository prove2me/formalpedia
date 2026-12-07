-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.HalfIntPR.w_im_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:07:00.661759+00:00
-- url     : https://prove2.me/submissions/401b3a2d-fb79-4c74-a41b-81fc05c14eda

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_6e.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormZInvLe
import Theorems.hex_8c.hex_7d.Thm_P2M_GlobalTheory_CompanionTheory_HalfIntPR_normSq_pos__a62d00773dab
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
theorem _root_.solution (z : ℍ) : 0 < (-1 / (z : ℂ)).im := by
  rw [w_im]; exact div_pos z.im_pos (normSq_pos' z)
end GlobalTheory.CompanionTheory.HalfIntPR
