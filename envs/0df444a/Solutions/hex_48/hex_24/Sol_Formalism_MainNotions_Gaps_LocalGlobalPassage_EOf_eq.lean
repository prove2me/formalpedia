-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LocalGlobalPassage.EOf_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:43:38.687926+00:00
-- url     : https://prove2.me/submissions/0735bfd4-90b9-4daa-b4f2-afd3af581168

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.DivisionValues (vw conjPl)
open Formalism.EigenvalueLevelCeiling (lix cut sc IsLatIn plc)
variable {K0 K : Type} [Field K0] [NumberField K0] [Field K] [NumberField K] [Algebra K0 K]
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
theorem _root_.solution {e0 : HeightOneSpectrum (𝓞 K0) → ℤ} (h : ∀ la, 0 ≤ e0 la) (v : HeightOneSpectrum (𝓞 K)) :
    (EOf e0 v : ℤ) = (v.asIdeal.ramificationIdx (𝓞 K0) : ℤ) * e0 (v.under (𝓞 K0)) :=
  Int.toNat_of_nonneg (mul_nonneg (Int.natCast_nonneg _) (h _))
end Formalism.MainNotions.Gaps.LocalGlobalPassage
