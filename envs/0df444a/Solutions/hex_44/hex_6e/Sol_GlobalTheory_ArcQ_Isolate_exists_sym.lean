-- Prove2me | solution 1 for GlobalTheory.ArcQ.Isolate.exists_sym
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T15:38:01.270686+00:00
-- url     : https://prove2.me/submissions/55a05314-1ec0-4bb9-a3a0-c802f722261b

import Mathlib
import Definitions.hex_9a.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsThetaL2NormSquared
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e4.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_Rationality_BetaPf
import Definitions.hex_bc.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntEqOfWeightedSumEqWithSmallErrors
import Theorems.hex_d6.hex_c5.Thm_P2M_GlobalTheory_ArcQ_Isolate_cc_mul__1ab32d8497cf
import Theorems.hex_29.hex_82.Thm_P2M_GlobalTheory_ArcQ_Isolate_cc_add__e427fd27f7cd
import Theorems.hex_8f.hex_3a.Thm_P2M_GlobalTheory_ArcQ_Isolate_cc_cc__a20ab0959a70
import Theorems.hex_10.hex_61.Thm_GlobalTheory_ArcQ_Isolate_trace_cc
import Theorems.hex_55.hex_7d.Thm_GlobalTheory_ArcQ_Isolate_cc_integral

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.L2.Pj Formalism.L2.PjFree Formalism.L2.Pj.QAt GlobalTheory.ArcQ GlobalTheory.Frames
open scoped LaurentSeries
open GlobalTheory GlobalTheory.ArcQ GlobalTheory.ArcQ.Isolate
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
namespace GlobalTheory.ArcQ.Isolate
theorem _root_.solution (a : 𝓞 E) : ∃ t : 𝓞 E, cc (t : E) = t ∧ ∀ μ : E, cc μ = μ →
    Algebra.trace ℚ E (μ * t) = 2 * Algebra.trace ℚ E (μ * a) := by
  refine ⟨⟨a + cc (a : E), a.2.add (cc_integral a.2)⟩, ?_, fun μ hμ => ?_⟩
  · change cc ((a : E) + cc (a : E)) = (a : E) + cc (a : E)
    rw [cc_add', cc_cc', add_comm]
  · change Algebra.trace ℚ E (μ * ((a : E) + cc (a : E))) = _
    rw [mul_add, map_add, ← trace_cc (μ * cc (a : E)), cc_mul', hμ, cc_cc']; ring
end GlobalTheory.ArcQ.Isolate
