-- Prove2me | solution 1 for GlobalTheory.T.exponential_gamma_integral_formula
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:23:52.13898+00:00
-- url     : https://prove2.me/submissions/e86013df-4bbe-4dda-a285-ddb712e14669

import Mathlib
import Definitions.hex_7f.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormula
import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_55.hex_60.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExponentialGammaIntegralFormulaStatement
import Theorems.hex_51.hex_c2.Thm_GlobalTheory_Chamber_DampedCone_damped


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Finset GlobalTheory.Chamber
open scoped InnerProductSpace
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : ℕ) (P R : Finset (SV k)) (Y : A0 k), IsPar P → R ⊆ P → ∃ m : A0 k, ∀ t : ℝ, 0 < t → ∀ l : A0 k, Integrable (fun H : aMQ (aP P) R => eLC l (t • m) H * gamP P R Y H) ∧ ∫ H : aMQ (aP P) R, eLC l (t • m) H * gamP P R Y H = ∑ S ∈ between P R, (-1) ^ (P \ S).card * epsOfC (P \ S) (wt S) l (t • m) * epsOfC (S \ R) (rt S) l (t • m) * eLC l (t • m) (pr S Y - pr R Y) := by
  first | exact @GlobalTheory.Chamber.DampedCone.damped | exact GlobalTheory.Chamber.DampedCone.damped | (intros; apply GlobalTheory.Chamber.DampedCone.damped <;> assumption)
end _root_.GlobalTheory.T
