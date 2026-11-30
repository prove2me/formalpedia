-- Prove2me | solution 1 for GlobalTheory.T.trace_form_divisibility_criterion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T05:29:42.113273+00:00
-- url     : https://prove2.me/submissions/123bef6d-65f1-4494-91f5-b5b84282efdb

import Mathlib
import Definitions.hex_70.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceFormDivisibilityCriterion
import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_1a.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceFormDivisibilityCriterionStatement
import Theorems.hex_e6.hex_c5.Thm_GlobalTheory_SkewTrace_exists_skew_perfect


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] (H : Host E) (N : ℕ), 0 < N → ∃ T : 𝓞 E →+ ℤ, (∀ c, T (H.bar c) = - T c) ∧ ∀ c : 𝓞 E, (∀ d : 𝓞 E, (N : ℤ) ∣ T (c * d)) → ∃ b : 𝓞 E, c = N • b := by
  first | exact @GlobalTheory.SkewTrace.exists_skew_perfect | exact GlobalTheory.SkewTrace.exists_skew_perfect | (intros; apply GlobalTheory.SkewTrace.exists_skew_perfect <;> assumption)
end _root_.GlobalTheory.T
