-- Prove2me | solution 1 for KStar.Consta.Params.uniform_iff_above_threshold
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:25:34.730798+00:00
-- url     : https://prove2.me/submissions/7872374f-98a4-4e49-aeb0-ef4d6c837858

import Mathlib
import Definitions.hex_a8.hex_ab.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_ExplicitConstants_UniformIffAboveThreshold

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Filter Set
open KStar KStar.Consta
open KStar.Consta.Params
variable (P : Params)
namespace KStar.Consta.Params
theorem _root_.solution (p : ℝ → ℝ → Prop) : P.Unif p ↔ P.UniformlyAboveThreshold p := by
  simp only [Unif, UniformlyAboveThreshold, eventually_atTop, ge_iff_le, mem_Icc, and_imp, Y]
end KStar.Consta.Params
