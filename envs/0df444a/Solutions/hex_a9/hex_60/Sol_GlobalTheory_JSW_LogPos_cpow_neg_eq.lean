-- Prove2me | solution 1 for GlobalTheory.JSW.LogPos.cpow_neg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:49:01.140039+00:00
-- url     : https://prove2.me/submissions/a43cdfeb-0801-4fd2-8176-120fa047df82

import Mathlib
import Definitions.hex_36.hex_71.Def_Development_AbelianVarietyTheory_Definitions_Divisors_UnrOutside
import Definitions.hex_41.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMaxLocLConjBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Complex ComplexConjugate
noncomputable section
open GlobalTheory GlobalTheory.JSW GlobalTheory.JSW.LogPos
namespace GlobalTheory.JSW.LogPos
theorem _root_.solution (q : ℕ) (σ : ℝ) : (q : ℂ) ^ (-(σ : ℂ)) = (((q : ℝ) ^ (-σ) : ℝ) : ℂ) := by
  rw [ofReal_cpow (Nat.cast_nonneg _), ofReal_natCast, ofReal_neg]
end GlobalTheory.JSW.LogPos
