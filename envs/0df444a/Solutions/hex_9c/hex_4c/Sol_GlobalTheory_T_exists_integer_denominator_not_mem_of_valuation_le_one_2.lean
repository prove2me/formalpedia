-- Prove2me | solution 2 for GlobalTheory.T.exists_integer_denominator_not_mem_of_valuation_le_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:22:46.101644+00:00
-- url     : https://prove2.me/submissions/585660b5-1433-40cc-93ca-c5a9184ea22f

import Mathlib
import Definitions.hex_d5.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerDenominatorNotMemOfValuationLeOne
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_23.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIntegerDenominatorNotMemOfValuationLeOneStatement
import Theorems.hex_aa.hex_11.Thm_GlobalTheory_IntegralDenom_exists_denom_not_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] (w : HeightOneSpectrum (𝓞 E)) (a : E), w.valuation E a ≤ 1 → ∃ s : 𝓞 E, s ∉ w.asIdeal ∧ ∃ r : 𝓞 E, (s : E) * a = r := by
  first | exact @GlobalTheory.IntegralDenom.exists_denom_not_mem | exact GlobalTheory.IntegralDenom.exists_denom_not_mem | (intros; apply GlobalTheory.IntegralDenom.exists_denom_not_mem <;> assumption)
end _root_.GlobalTheory.T
