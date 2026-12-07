-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.RankinSelberg.differentiable_euler_two
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:45:18.968111+00:00
-- url     : https://prove2.me/submissions/7fd07c40-28a3-4246-979f-85f04cbe1125

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_ed.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergArchimedeanFactor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelberg
theorem solution : Differentiable ℂ (fun s : ℂ => 1 - (2 : ℂ) ^ (1 - s)) := by 
  first | fun_prop | exact differentiable_const _ | exact differentiable_id | exact contDiff_const | exact contDiff_id
