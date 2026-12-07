-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GamEquiv.localLFactor_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:43:46.762969+00:00
-- url     : https://prove2.me/submissions/94247246-1691-4bd3-b7f5-ea10203e4121

import Mathlib
import Definitions.hex_12.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_LocalFunctionalEquationFinite
import Definitions.hex_65.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GammaFactorTransportRingEquiv
import Theorems.hex_2e.hex_28.Thm_GlobalTheory_CompanionTheory_GamEquiv_residueCard_eq
import Theorems.hex_2d.hex_85.Thm_GlobalTheory_CompanionTheory_GamEquiv_isUnramified_comp_iff
import Theorems.hex_75.hex_7b.Thm_GlobalTheory_CompanionTheory_GamEquiv_unif_comp
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_74.hex_1f.Thm_GroundTheory_LocalField_localLFactor_of_isUnramified
import Theorems.hex_ba.hex_9f.Thm_GroundTheory_LocalField_localLFactor_of_not_isUnramified


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel Topology NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GamEquiv
variable {F F' : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field F'] [ValuativeRel F'] [TopologicalSpace F'] [IsNonarchimedeanLocalField F']
variable (φ : F ≃+* F') (h1 : Continuous φ) (h2 : Continuous φ.symm)
include h1 h2
variable [MeasurableSpace F] [BorelSpace F] [MeasurableSpace F'] [BorelSpace F']
namespace GlobalTheory.CompanionTheory.GamEquiv
theorem _root_.solution (μ : F'ˣ →* ℂˣ) (s : ℂ) :
    localLFactor (μ.comp (um φ)) s = localLFactor μ s := by
  by_cases hμ : IsUnramifiedChar μ
  · rw [localLFactor_of_isUnramified hμ,
      localLFactor_of_isUnramified ((isUnramified_comp_iff φ h1 h2 μ).mpr hμ),
      unif_comp φ h1 h2 hμ, residueCard_eq φ h1 h2]
  · rw [localLFactor_of_not_isUnramified hμ,
      localLFactor_of_not_isUnramified (mt (isUnramified_comp_iff φ h1 h2 μ).mp hμ)]
end GlobalTheory.CompanionTheory.GamEquiv
