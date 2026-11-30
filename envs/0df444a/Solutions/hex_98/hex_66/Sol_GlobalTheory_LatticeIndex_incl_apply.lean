-- Prove2me | solution 1 for GlobalTheory.LatticeIndex.incl_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T05:02:22.969193+00:00
-- url     : https://prove2.me/submissions/db228a60-8ebb-429e-a14f-bf32a8f6989e

import Mathlib
import Definitions.hex_4f.hex_58.Def_Development_AbelianVarietyTheory_Definitions_PlaceAdaptation_AdaptStd
import Definitions.hex_24.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_IndexRangeMatrix
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.LatticeIndex
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace GlobalTheory.LatticeIndex
theorem _root_.solution (v : Fin n → 𝓞 E) (i : Fin n) : incl E n v i = algebraMap (𝓞 E) E (v i) := rfl
end GlobalTheory.LatticeIndex
