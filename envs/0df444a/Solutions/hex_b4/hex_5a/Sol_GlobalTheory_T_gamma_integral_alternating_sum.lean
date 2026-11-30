-- Prove2me | solution 1 for GlobalTheory.T.gamma_integral_alternating_sum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:52:14.493056+00:00
-- url     : https://prove2.me/submissions/77b6eedd-650e-4d99-88e1-569630495255

import Mathlib
import Definitions.hex_dc.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GammaIntegralAlternatingSum
import Mathlib
import Definitions.hex_d0.hex_4d.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_InverseChamberMap
import Definitions.hex_39.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EpsOfCZero
import Definitions.hex_18.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GammaIntegralAlternatingSumStatement
import Theorems.hex_4b.hex_3f.Thm_GlobalTheory_Chamber_integrable_gamma_and_integral_exp_mul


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
theorem _root_.solution : ∀ (k : ℕ) (P R : Finset (SV k)) (Y : A0 k), IsPar P → R ⊆ P → Integrable (fun H : aMQ (aP P) R => gamP P R Y H) ∧ ∀ l ∈ generic k, ∫ H : aMQ (aP P) R, eL l H * gamP P R Y H = ∑ S ∈ between P R, (-1) ^ (P \ S).card * epsHat P S l * eps S R l * eL l (pr S Y - pr R Y) := by
  first | exact @GlobalTheory.Chamber.integrable_gamma_and_integral_exp_mul | exact GlobalTheory.Chamber.integrable_gamma_and_integral_exp_mul | (intros; apply GlobalTheory.Chamber.integrable_gamma_and_integral_exp_mul <;> assumption)
end _root_.GlobalTheory.T
