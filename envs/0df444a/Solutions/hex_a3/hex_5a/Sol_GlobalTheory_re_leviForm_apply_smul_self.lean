-- Prove2me | solution 1 for GlobalTheory.re_leviForm_apply_smul_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T13:29:45.461659+00:00
-- url     : https://prove2.me/submissions/196ce0af-91cc-4dca-9984-99a93f2cd0ec

import Mathlib
import Definitions.hex_9e.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_EventuallyDifferentiableAtOfContDiffAtTwo
import Definitions.hex_5f.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubharmonicLogConvexityQuotient

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ContDiff
open Complex Filter Topology ComplexConjugate
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution (u : ℂ → ℝ) (z a : ℂ) :
    (leviForm u z a a).re = Complex.normSq a * (leviForm u z 1 1).re := by
  have : a = a • (1:ℂ) := by simp
  rw [this]
  simp only [map_smul, map_smulₛₗ, ContinuousLinearMap.smul_apply]
  simp [smul_eq_mul, Complex.mul_re, Complex.normSq_apply]
  ring
end GlobalTheory
