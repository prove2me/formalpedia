-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSFT.Assemble.fourier_gaussian_of_basic_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T22:17:24.912483+00:00
-- url     : https://prove2.me/submissions/86d4bfd2-a5f3-4b45-9b85-7bfec2fe8237

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_74.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneDim
import Definitions.hex_8f.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMixedToEuclideanConjSqRat
import Definitions.hex_f5.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoeAbsNormUnitsPrimeIdealUnit
import Definitions.hex_18.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFourierCosetIndValBall
import Definitions.hex_25.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SymplecticFourierGaussian
import Theorems.hex_ed.hex_de.Thm_GlobalTheory_CompanionTheory_RSFT_Assemble_fourier_eq
import Theorems.hex_8c.hex_f3.Thm_GroundTheory_Automorphic_Adele2_schwartzBruhatTensor2_mem
import Theorems.hex_d7.hex_bf.Thm_GroundTheory_Automorphic_GodementSection_restrictedTensor2_mem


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
theorem _root_.solution : B0 → FT := by
  intro hB γ hγ S Ψ hΨ
  have hm : restrictedTensor2 S Ψ ∈ Adele2.finiteSchwartzBruhat2 ℚ := GodementSection.restrictedTensor2_mem S hΨ
  exact ⟨Adele2.schwartzBruhatTensor2_mem γ hm, funext (fourier_eq hB γ hγ S Ψ hΨ)⟩
end GlobalTheory.CompanionTheory.RSFT.Assemble
