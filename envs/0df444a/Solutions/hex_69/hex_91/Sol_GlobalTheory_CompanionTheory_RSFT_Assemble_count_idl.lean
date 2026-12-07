-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSFT.Assemble.count_idl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:40:08.953599+00:00
-- url     : https://prove2.me/submissions/8b1f4f94-f896-47f9-888d-b1c53e6bba97

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_74.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneDim
import Definitions.hex_8f.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMixedToEuclideanConjSqRat
import Definitions.hex_f5.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoeAbsNormUnitsPrimeIdealUnit
import Definitions.hex_18.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFourierCosetIndValBall
import Definitions.hex_25.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SymplecticFourierGaussian

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GodementSection (localChar adeleAt glAt restrictedTensor2 vecAt awayIntegral awayBox)
open GroundTheory.Automorphic.GJMatrix (cosetInd localTensor localFourierPi localMeasurePi)
open Ad3 Ad3.R GlobalTheory.CompanionTheory.RSFT
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate SchwartzMap nonZeroDivisors Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSFT GlobalTheory.CompanionTheory.RSFT.Assemble
namespace GlobalTheory.CompanionTheory.RSFT.Assemble
theorem _root_.solution (S : Finset Pl) (N : S → ℤ) (w : Pl) :
    FractionalIdeal.count ℚ w (idl S N : FractionalIdeal (𝓞 ℚ)⁰ ℚ) = if h : w ∈ S then N ⟨w, h⟩ else 0 := by
  refine count_finprod_primeIdealUnit_zpow _ ?_ w
  rw [Filter.eventually_cofinite]
  refine S.finite_toSet.subset fun u hu => ?_
  by_contra huS
  exact hu (dif_neg fun h => huS (Finset.mem_coe.2 h))
end GlobalTheory.CompanionTheory.RSFT.Assemble
