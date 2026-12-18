-- Prove2me | solution 1 for P2M_GlobalTheory_T_finite_maximal_ideals_containing_natCast__6231199b20ec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T00:34:35.417491+00:00
-- url     : https://prove2.me/submissions/92358e3c-91b2-4736-9a2a-759d4f72166b

import Mathlib
import Definitions.hex_ff.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMaximalIdealsContainingNatCast
import Mathlib
import Definitions.hex_59.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CmHostUnitAddConjEqOne
import Definitions.hex_d3.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteMaximalIdealsContainingNatCastStatement
import Theorems.hex_38.hex_96.Thm_GlobalTheory_LowDat_finite_maximal_ideals_containing_natCast


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LowDat GlobalTheory.LowFilt
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {E : Type} [Field E] [NumberField E] (n : ℕ) (hn : 0 < n),
    {𝔮 : Ideal (𝓞 E) | 𝔮.IsMaximal ∧ (n : 𝓞 E) ∈ 𝔮}.Finite := by
  first | exact @GlobalTheory.LowDat.finite_maximal_ideals_containing_natCast | exact GlobalTheory.LowDat.finite_maximal_ideals_containing_natCast | (intros; apply GlobalTheory.LowDat.finite_maximal_ideals_containing_natCast <;> assumption)
end _root_.GlobalTheory.T
