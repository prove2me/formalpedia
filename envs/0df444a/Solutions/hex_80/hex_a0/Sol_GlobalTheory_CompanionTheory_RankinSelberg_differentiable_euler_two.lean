-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelberg.differentiable_euler_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:04.999734+00:00
-- url     : https://prove2.me/submissions/ebb8a22c-3731-412f-a134-4c2710c75e0d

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
namespace GlobalTheory.CompanionTheory.RankinSelberg
theorem _root_.solution : Differentiable ℂ (fun s : ℂ => 1 - (2 : ℂ) ^ (1 - s)) := by
  intro s
  have h : DifferentiableAt ℂ (fun s : ℂ => (2 : ℂ) ^ (1 - s)) s :=
    DifferentiableAt.const_cpow (by fun_prop) (Or.inl two_ne_zero)
  exact (differentiableAt_const _).sub h
end GlobalTheory.CompanionTheory.RankinSelberg
