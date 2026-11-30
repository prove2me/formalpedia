-- Prove2me | solution 1 for GlobalTheory.SkewTrace.fadd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:23:02.905152+00:00
-- url     : https://prove2.me/submissions/58c82cd9-ed0b-45ab-a365-fc8b27cea989

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_bd.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormEqNegOne
import Definitions.hex_70.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceFormDivisibilityCriterion

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.SkewTrace
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
local notation "cj" => IsCMField.complexConj E
namespace GlobalTheory.SkewTrace
theorem _root_.solution {I : FractionalIdeal (𝓞 E)⁰ E} {a b : E} (ha : a ∈ I) (hb : b ∈ I) : a + b ∈ I :=
  (I : Submodule (𝓞 E) E).add_mem ha hb
end GlobalTheory.SkewTrace
