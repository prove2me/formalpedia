-- Prove2me | solution 1 for Formalism.MainNotions.Gaps.LocalGlobalPassage.bc_mem_locC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:12:48.305183+00:00
-- url     : https://prove2.me/submissions/3886f978-6dad-4d00-9ff8-e98d2875819b

import Definitions.hex_d6.hex_db.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_ExampleSatisfiesConditionsAtFive
import Definitions.hex_ac.hex_d2.Def_Formalism_SharpRestriction_Divisibility_WeightAlgebra
import Definitions.hex_2d.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndexDeterminant_NegLogValuation
import Definitions.hex_4d.hex_56.Def_Formalism_MirabolicMackeyTheory_MirabolicMackeyProofs_ThreeForms
import Definitions.hex_27.hex_bb.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ExistsBasisOfPid
import Definitions.hex_0e.hex_13.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_WeightParameterMemUnitInterval
import Theorems.hex_38.hex_44.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_bc_smulR
import Theorems.hex_02.hex_a8.Thm_Formalism_MainNotions_Gaps_LocalGlobalPassage_isUnit_algO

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
variable {R K F : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
  [AddCommGroup F] [Module K F] [Module R F] [IsScalarTower R K F] (v : HeightOneSpectrum R)
namespace Formalism.MainNotions.Gaps.LocalGlobalPassage
theorem _root_.solution (N : Submodule R F) {x : F} (hx : x ∈ localization₂ v.asIdeal N) : bcC (K := K) v x ∈ locC (K := K) v N := by
  obtain ⟨s, hs, hsx⟩ := hx
  obtain ⟨u, hu⟩ := isUnit_algO (K := K) v hs
  have h1 : bcC (K := K) v (s • x) ∈ locC (K := K) v N := Submodule.subset_span ⟨_, hsx, rfl⟩
  rw [bc_smulR, ← hu] at h1
  have h2 := (locC (K := K) v N).smul_mem (↑u⁻¹ : v.adicCompletionIntegers K) h1
  rwa [smul_smul, Units.inv_mul, one_smul] at h2
end Formalism.MainNotions.Gaps.LocalGlobalPassage
