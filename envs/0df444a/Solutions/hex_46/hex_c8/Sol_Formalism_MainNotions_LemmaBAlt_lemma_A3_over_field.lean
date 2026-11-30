-- Prove2me | solution 1 for Formalism.MainNotions.LemmaBAlt.lemma_A3_over_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:58:13.863621+00:00
-- url     : https://prove2.me/submissions/c3fe4ffd-b3ec-44f8-bee0-922888fa414f

import Definitions.hex_f2.hex_c4.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_DividedPowerZeroOfGlActionZero
import Definitions.hex_c9.hex_ea.Def_Formalism_SharpRestriction_GrowthBounds_RootWeights_DerivativeValuationBounds
import Definitions.hex_b9.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_ComponentsInFiltrationContractionSingle
import Theorems.hex_81.hex_90.Thm_Formalism_MainNotions_LemmaBAlt_mem_span_words_of_valuation_bounds
import Theorems.hex_72.hex_00.Thm_Formalism_MainNotions_LemmaBAlt_valuation_bounds_of_mem_span_words
import Theorems.hex_ee.hex_2b.Thm_Formalism_MainNotions_LemmaBAlt_valuation_bounds_iff_mem_span_words

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees
open Formalism Formalism.MainNotions Formalism.MainNotions.LemmaBAlt
variable {N n : ℕ} (LL : Letters (Fin N)) (B : Fin N → ℕ)
namespace Formalism.MainNotions.LemmaBAlt
theorem _root_.solution (D : Formalism.BasicNotions.D7) (hW : WordValuationBounds) (hV : ValuationsAdditive D) (h17 : PathBasisOverRing D) (h18 : FirstLettersLowerSet D) [NeZero n]
    (F : Type) [Field F] (th M : Fin N → ℤ) : A3at F N n LL B th M :=
  (valuation_bounds_iff_mem_span_words LL B F th M).2 fun _ =>
    ⟨fun h => mem_span_words_of_valuation_bounds LL B D hV h17 h18 F th M h.1 h.2, fun h => valuation_bounds_of_mem_span_words LL B D hW h17 F th M h⟩
end Formalism.MainNotions.LemmaBAlt
