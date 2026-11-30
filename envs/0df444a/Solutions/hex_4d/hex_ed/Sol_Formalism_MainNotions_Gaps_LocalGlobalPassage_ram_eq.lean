-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LocalGlobalPassage.ram_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T12:02:54.600078+00:00
-- url     : https://prove2.me/submissions/2cbbdd5c-4ed7-4493-8380-c03cce8e3053

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
import Theorems.hex_36.hex_21.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_liesOver_under

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LocalGlobalPassage
variable {K0 K : Type} [Field K0] [NumberField K0] [Field K] [NumberField K] [Algebra K0 K]
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
theorem _root_.solution (v : HeightOneSpectrum (𝓞 K)) :
    (v.under (𝓞 K0)).asIdeal.ramificationIdx' v.asIdeal = v.asIdeal.ramificationIdx (𝓞 K0) := by
  have := liesOver_under (K0 := K0) v
  exact Ideal.ramificationIdx'_eq_ramificationIdx _ _ (v.under (𝓞 K0)).ne_bot
end Formalism.MainNotions.Gaps.LocalGlobalPassage
