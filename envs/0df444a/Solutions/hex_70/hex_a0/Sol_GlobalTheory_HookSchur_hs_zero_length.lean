-- Prove2me | solution 1 for GlobalTheory.HookSchur.hs_zero_length
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T10:24:07.942506+00:00
-- url     : https://prove2.me/submissions/e2cde6ad-d511-4640-b9bc-f857ee3b1fd9

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_f0.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookDeterminantRatio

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
open GlobalTheory GlobalTheory.HookSchur
variable {R : Type} [CommRing R] (x : ℕ → R)
namespace GlobalTheory.HookSchur
theorem _root_.solution (N r : ℕ) : hs x N 0 r = if r = 0 then 1 else 0 := by
  cases N <;> rfl
end GlobalTheory.HookSchur
