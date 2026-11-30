-- Prove2me | solution 1 for GlobalTheory.LKTorus.Model.conjCC_invol
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T20:06:22.434488+00:00
-- url     : https://prove2.me/submissions/55cc4f3e-8719-42ef-b606-55b2413b031f

import Mathlib
import Definitions.hex_b4.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSub
import Definitions.hex_e9.hex_f6.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsingletonComplex

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LKTorus GlobalTheory.LKTorus.Model
open Complex
namespace GlobalTheory.LKTorus.Model
theorem _root_.solution (z : ℂ × ℂ) : conjCC (conjCC z) = z := by
  simp [conjCC_apply]
end GlobalTheory.LKTorus.Model
