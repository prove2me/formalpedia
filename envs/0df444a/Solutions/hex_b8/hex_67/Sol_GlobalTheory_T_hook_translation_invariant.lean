-- Prove2me | solution 1 for GlobalTheory.T.hook_translation_invariant
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:24:27.391557+00:00
-- url     : https://prove2.me/submissions/39c35327-0c14-4e93-b809-81c3d598c22d

import Mathlib
import Definitions.hex_0d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookTranslationInvariant
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_a5.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookTranslationInvariantStatement
import Theorems.hex_82.hex_c4.Thm_GlobalTheory_FlagHookShift_shift_invariant


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (N k : ℕ) (a : ℝ), 2 ≤ k → k ≤ N → aeval (fun i : Fin N => (X i + C a : MvPolynomial (Fin N) ℝ)) (hookR N k) = hookR N k ∧ aeval (fun i : Fin N => (X i + C a : MvPolynomial (Fin N) ℝ)) (detE (rho N)) = detE (rho N) := by
  first | exact @GlobalTheory.FlagHookShift.shift_invariant | exact GlobalTheory.FlagHookShift.shift_invariant | (intros; apply GlobalTheory.FlagHookShift.shift_invariant <;> assumption)
end _root_.GlobalTheory.T
