-- Prove2me | solution 1 for GlobalTheory.FlagHookShift.eval_zero_shiftE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:46:14.634136+00:00
-- url     : https://prove2.me/submissions/3f6ac1cb-38d2-4400-a61f-846789cdc8af

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_0d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookTranslationInvariant
import Theorems.hex_b2.hex_fb.Thm_GlobalTheory_FlagHookShift_eval_shiftE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHookShift
namespace GlobalTheory.FlagHookShift
theorem _root_.solution {N : ℕ} (n : Fin N → ℕ) : (shiftE n).eval 0 = detE n := by
  have := eval_shiftE n 0
  simpa using this
end GlobalTheory.FlagHookShift
