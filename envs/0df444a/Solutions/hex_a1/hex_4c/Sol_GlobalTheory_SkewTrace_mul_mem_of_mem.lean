-- Prove2me | solution 1 for GlobalTheory.SkewTrace.mul_mem_of_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:23:06.426905+00:00
-- url     : https://prove2.me/submissions/bd1c3e70-6d5b-4f0d-a7ac-e6386eee1ae6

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
theorem _root_.solution (I : FractionalIdeal (𝓞 E)⁰ E) (a : 𝓞 E) {z : E} (hz : z ∈ I) : (a : E) * z ∈ I := by
  have := (I : Submodule (𝓞 E) E).smul_mem a hz
  rwa [Algebra.smul_def] at this
end GlobalTheory.SkewTrace
