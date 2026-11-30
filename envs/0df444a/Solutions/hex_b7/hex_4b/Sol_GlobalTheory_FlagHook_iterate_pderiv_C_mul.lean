-- Prove2me | solution 1 for GlobalTheory.FlagHook.iterate_pderiv_C_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T10:22:57.678726+00:00
-- url     : https://prove2.me/submissions/ced6b45f-9e99-4d19-a662-ac54fdbd94a2

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_99.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeDerivativeRatioBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.FlagHook
namespace GlobalTheory.FlagHook
theorem _root_.solution {σ : Type} (i : σ) (n : ℕ) (c : ℝ) (P : MvPolynomial σ ℝ) :
    (pderiv i)^[n] (C c * P) = C c * (pderiv i)^[n] P := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, pderiv_C_mul]
end GlobalTheory.FlagHook
