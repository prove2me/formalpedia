-- Prove2me | solution 1 for Formalism.MainNotions.flipTwoThree.star_mem_ring_of_integers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T10:23:59.046492+00:00
-- url     : https://prove2.me/submissions/3f4295e4-ddba-4937-bf8b-5ac447d6ed4a

import Definitions.hex_f2.hex_29.Def_Formalism_SharpRestriction_GlobalSchurBounds_SlopeMaxOpenOfHookTwoLeV
import Definitions.hex_c4.hex_da.Def_Formalism_LocalRingCardinality_PosOfIsomEmb
import Definitions.hex_fa.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_TransferenceMinima
import Definitions.hex_d6.hex_1d.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_UpperSlopeOfMaximalConstant
import Definitions.hex_57.hex_f7.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PShortFrame
import Definitions.hex_f2.hex_0b.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_PCoord
import Definitions.hex_c8.hex_d0.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingIntegralNormalised
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_d3.hex_3e.Def_Formalism_SharpRestriction_GlobalSchurBounds_TotallyPositiveTraceGeOfNormDiscr
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipTwoThree
open Module NumberField Formalism.BasicNotions
open scoped nonZeroDivisors
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace Formalism.MainNotions.flipTwoThree
theorem _root_.solution (a : E) (ha : a ∈ (algebraMap (𝓞 E) E).range) : star a ∈ (algebraMap (𝓞 E) E).range := by
  obtain ⟨o, rfl⟩ := ha
  have h1 : IsIntegral ℤ (algebraMap (𝓞 E) E o) := RingOfIntegers.isIntegral_coe o
  have h2 : IsIntegral ℤ ((starRingEnd E) (algebraMap (𝓞 E) E o)) := map_isIntegral_int (starRingEnd E) h1
  exact (IsIntegralClosure.isIntegral_iff (A := 𝓞 E)).mp h2
end Formalism.MainNotions.flipTwoThree
