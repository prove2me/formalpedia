-- Prove2me | solution 1 for GlobalTheory.KapBound.eval_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T11:18:17.170662+00:00
-- url     : https://prove2.me/submissions/05c1d9f6-ce1e-4905-bb1c-4c88e762c5c2

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_2f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaFormulaHookSchurStatement
import Definitions.hex_a5.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookTranslationInvariantStatement
import Definitions.hex_d8.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HookQuotientCoefficientBoundStatement
import Definitions.hex_da.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IteratedDerivativeHomogeneousBoundStatement
import Definitions.hex_96.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VandermondeDerivativeRatioBoundStatement
import Definitions.hex_23.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaHookBound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Finset GlobalTheory.FlagHook Formalism.DegreeFormula
open GlobalTheory GlobalTheory.KapBound
namespace GlobalTheory.KapBound
theorem _root_.solution {σ : Type} (a : ℝ) (v : σ → ℝ) (P : MvPolynomial σ ℝ) :
    eval (fun j => v j - a) (aeval (fun j : σ => (X j + C a : MvPolynomial σ ℝ)) P) = eval v P := by
  induction P using MvPolynomial.induction_on with
  | C r => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p j hp =>
    simp only [map_mul, hp, aeval_X, map_add, eval_X, eval_C, sub_add_cancel]
end GlobalTheory.KapBound
