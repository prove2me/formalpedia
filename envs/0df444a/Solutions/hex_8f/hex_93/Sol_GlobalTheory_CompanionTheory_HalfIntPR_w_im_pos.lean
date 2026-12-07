-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.HalfIntPR.w_im_pos
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T08:04:30.519303+00:00
-- url     : https://prove2.me/submissions/395f388f-a3d7-45ec-b691-596b5270c109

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
theorem solution (z : ℍ) : 0 < (-1 / (z : ℂ)).im := by
  rw [neg_div, Complex.neg_im, one_div, Complex.inv_im, neg_div, neg_neg]
  exact div_pos z.im_pos (Complex.normSq_pos.mpr z.ne_zero)
