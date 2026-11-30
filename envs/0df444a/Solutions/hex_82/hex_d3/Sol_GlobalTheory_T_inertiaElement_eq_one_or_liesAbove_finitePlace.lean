-- Prove2me | solution 1 for GlobalTheory.T.inertiaElement_eq_one_or_liesAbove_finitePlace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T08:29:01.692717+00:00
-- url     : https://prove2.me/submissions/2b31a80c-ce02-491d-a9f5-dfbd871c10c5

import Mathlib
import Definitions.hex_41.hex_43.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertiaElementEqOneOrLiesAboveFinitePlace
import Definitions.hex_dd.hex_44.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_ModGDefs
import Definitions.hex_0c.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_InertiaElementEqOneOrLiesAboveFinitePlaceStatement
import Theorems.hex_03.hex_0e.Thm_GlobalTheory_inertiaEl_eq_one_or_liesAbove


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.HilbertClassField
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω) (g : Ω ≃ₐ[E] Ω), ReciprocityTheory.ChartRestriction.L1.InertiaEl A g → g = 1 ∨ ∃ v : HeightOneSpectrum (𝓞 E), LiesAbove A v := by
  first | exact @GlobalTheory.inertiaEl_eq_one_or_liesAbove | exact GlobalTheory.inertiaEl_eq_one_or_liesAbove | (intros; apply GlobalTheory.inertiaEl_eq_one_or_liesAbove <;> assumption)
end _root_.GlobalTheory.T
