-- Prove2me | solution 1 for GlobalTheory.AltCoeffPow.iterate_pderiv_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:31:48.109263+00:00
-- url     : https://prove2.me/submissions/f728cbc3-1470-4e52-880b-44a2a68e96c7

import Mathlib
import Definitions.hex_23.hex_5a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AltCoeffRho
import Definitions.hex_e0.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingCoefficientFormula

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
open GlobalTheory GlobalTheory.AltCoeffPow
namespace GlobalTheory.AltCoeffPow
theorem _root_.solution {α : Type} [DecidableEq α] (i : α) (s : α →₀ ℕ) (c : ℝ) (m : ℕ) :
    (pderiv i)^[m] (monomial s c) =
      monomial (s - Finsupp.single i m) (c * ((s i).descFactorial m : ℝ)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply', ih, pderiv_monomial, tsub_tsub, ← Finsupp.single_add,
      Nat.descFactorial_succ]
    congr 1
    simp only [Finsupp.tsub_apply, Finsupp.single_eq_same, Nat.cast_mul]
    ring
end GlobalTheory.AltCoeffPow
