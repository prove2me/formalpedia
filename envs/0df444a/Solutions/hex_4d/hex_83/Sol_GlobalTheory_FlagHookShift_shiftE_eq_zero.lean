-- Prove2me | solution 1 for GlobalTheory.FlagHookShift.shiftE_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:23:07.232121+00:00
-- url     : https://prove2.me/submissions/4b663314-1658-4f70-b143-1c8b88b24426

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_0d.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookTranslationInvariant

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
theorem _root_.solution {N : ℕ} (n : Fin N → ℕ) {c d : Fin N} (h : c ≠ d) (hn : n c = n d) :
    shiftE n = 0 := by
  unfold shiftE
  apply Matrix.det_zero_of_column_eq h
  intro k
  simp [hn]
end GlobalTheory.FlagHookShift
