-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelberg.eq_of_punctured
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:17:09.848899+00:00
-- url     : https://prove2.me/submissions/9592a503-d311-4dce-9f40-570990abd9db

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
theorem _root_.solution {f g : ℂ → ℂ} {a : ℂ} (hf : ContinuousAt f a) (hg : ContinuousAt g a)
    (h : f =ᶠ[𝓝[≠] a] g) : f a = g a :=
  tendsto_nhds_unique_of_eventuallyEq (hf.tendsto.mono_left nhdsWithin_le_nhds)
    (hg.tendsto.mono_left nhdsWithin_le_nhds) h
end GlobalTheory.CompanionTheory.RankinSelberg
