-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.HalfIntPR.norm_w
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T08:04:28.334108+00:00
-- url     : https://prove2.me/submissions/e533241c-60d4-4c37-b396-275339c0dc13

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
theorem solution (z : ℍ) : ‖(-1 / (z : ℂ))‖ = ‖(z : ℂ)‖⁻¹ := by
  simp
