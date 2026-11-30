-- Prove2me | solution 1 for GlobalTheory.FlagHookShift.telescope
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:42:07.540057+00:00
-- url     : https://prove2.me/submissions/ac21474a-f23f-4c62-b324-116850aa8dc1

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
theorem _root_.solution {R : Type} [CommRing R] (T : ℕ → R) (m : ℕ) :
    ∑ r ∈ range (m + 1), (-1 : R) ^ r * (T r + if r = 0 then 0 else T (r - 1)) =
      (-1) ^ m * T m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Finset.sum_range_succ, ih]; simp; ring
end GlobalTheory.FlagHookShift
