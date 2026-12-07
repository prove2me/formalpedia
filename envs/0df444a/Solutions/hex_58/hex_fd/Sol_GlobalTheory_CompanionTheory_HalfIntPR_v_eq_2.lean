-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.HalfIntPR.v_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:01:34.625478+00:00
-- url     : https://prove2.me/submissions/e4aa3d77-3837-4cac-a29a-13aab99e7111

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
theorem solution (Y T : ℝ) : ((Y : ℂ) + I * (T : ℂ)) = (starRingEnd ℂ) ((Y : ℂ) - I * (T : ℂ)) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
