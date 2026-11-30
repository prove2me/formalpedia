-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LocalGlobalPassage.iota_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:47:18.61117+00:00
-- url     : https://prove2.me/submissions/b6185d64-4e65-4f83-8727-091d074cd2ea

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
import Theorems.hex_06.hex_d8.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_isDVR_OO
import Theorems.hex_e2.hex_a8.Thm_Formalism_EigenvalueLevelCeiling_ThreeFormsAlt_mem_localization_iff_mem_span
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
open Formalism.HermitianLatticesTheory (lidx localization₂ locLen locS)
open Formalism.EigenvalueLevelCeiling.ThreeFormsAlt (OO isDVR_OO mem_localization_iff_mem_span)
open Formalism.HermitianLatticesTheory
variable {K0 K : Type} [Field K0] [NumberField K0] [Field K] [NumberField K] [Algebra K0 K]
  {Z0 : Type} [AddCommGroup Z0] [Module K0 Z0] [FiniteDimensional K0 Z0] [Module (𝓞 K0) Z0] [IsScalarTower (𝓞 K0) K0 Z0]
  {n : ℕ}
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
theorem _root_.solution (ι : Z0 →ₗ[K0] (Fin n → K)) (s : 𝓞 K0) (x : Z0) :
    ι (s • x) = (algebraMap (𝓞 K0) (𝓞 K) s) • ι x := by
  rw [← algebraMap_smul K0 s x, map_smul, ← algebraMap_smul K (algebraMap (𝓞 K0) (𝓞 K) s) (ι x),
    ← algebraMap_smul K (algebraMap (𝓞 K0) K0 s) (ι x)]
  congr 1
end Formalism.MainNotions.Gaps.LocalGlobalPassage
