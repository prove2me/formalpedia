-- Prove2me | solution 1 for GlobalTheory.FlagHook.KapFormula.sum_hook_indicator
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:54:50.266364+00:00
-- url     : https://prove2.me/submissions/b21234ce-3b50-4203-8150-19b3dd395e2c

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_ae.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCoefficientFormulaStatement
import Definitions.hex_f6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreeVandermondeStatement
import Definitions.hex_b2.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumStatement
import Definitions.hex_71.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookFunctionalPowerSumOtherStatement
import Definitions.hex_9d.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaFormulaHookSchur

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
open GlobalTheory GlobalTheory.FlagHook GlobalTheory.FlagHook.KapFormula
namespace GlobalTheory.FlagHook.KapFormula
theorem _root_.solution (a r : ℕ) : ∀ N : ℕ,
    ∑ c ∈ range (N + 1), (if c = 0 then a else if c ≤ r then 1 else 0) = a + min N r
  | 0 => by simp
  | N + 1 => by
    rw [Finset.sum_range_succ, solution a r N]
    simp only [Nat.succ_ne_zero, if_false]
    split_ifs <;> omega
end GlobalTheory.FlagHook.KapFormula
