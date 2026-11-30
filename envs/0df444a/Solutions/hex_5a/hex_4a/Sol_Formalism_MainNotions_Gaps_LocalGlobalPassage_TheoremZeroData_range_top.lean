-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LocalGlobalPassage.TheoremZeroData.range_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:52:11.526644+00:00
-- url     : https://prove2.me/submissions/d1f76c58-a094-4109-888e-10a51e332e2a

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
variable {K : Type} [Field K] [NumberField K] [StarRing K]
variable {Bs : DefBase K} {Df : DefSide Bs} {S : IndefData Df} {P' : Type} [Group P'] [Finite P'] {c : OnConst}
  {O : OnObj S P' c} {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} [Algebra B.KO K]
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
namespace TheoremZeroData
theorem _root_.solution (t : TheoremZeroData O B P) (k : Bool) (j : Bs.J) : Submodule.span K (Set.range (t.ι k j)) = ⊤ := by
  rw [eq_top_iff, ← t.Ms_top j, t.Ms_eq k j]
  have hsub : Submodule.span (𝓞 K) (t.ι k j '' ((t.run k j).M0 : Set _)) ≤
      (Submodule.span K (Set.range (t.ι k j))).restrictScalars (𝓞 K) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨z, _, rfl⟩
    exact Submodule.subset_span ⟨z, rfl⟩
  exact Submodule.span_le.mpr hsub
end TheoremZeroData
end Formalism.MainNotions.Gaps.LocalGlobalPassage
