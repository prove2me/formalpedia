-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LocalGlobalPassage.Run.eLa_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:52:09.141144+00:00
-- url     : https://prove2.me/submissions/ad1b5546-61f2-4047-8fd5-42ccdf6003d1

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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.LocalGlobalPassage
open Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Indef Formalism.L2.Indef.Tree
open Formalism.DivisionValues (vw conjPl)
open Formalism.EigenvalueLevelCeiling (lix cut sc IsLatIn plc)
open Formalism.MainNotions.Gaps.LocalGlobalPassage.Run
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} (Q : Run D B P)
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage.Run
theorem _root_.solution (la : HeightOneSpectrum (𝓞 B.KO)) : (Q.T : ℝ) * Q.nus la ≤ (Q.eLa la : ℝ) := by
  refine le_trans ?_ (Int.le_ceil _)
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  split_ifs <;> linarith
end Formalism.MainNotions.Gaps.LocalGlobalPassage.Run
