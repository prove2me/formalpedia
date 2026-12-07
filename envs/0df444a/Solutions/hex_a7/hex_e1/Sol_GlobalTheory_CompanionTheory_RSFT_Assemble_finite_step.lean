-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSFT.Assemble.finite_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:18:05.355538+00:00
-- url     : https://prove2.me/submissions/dfa60cd4-f4c3-4353-9584-07e065f6da9d

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_74.hex_50.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_OneDim
import Definitions.hex_8f.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NormMixedToEuclideanConjSqRat
import Definitions.hex_f5.hex_1e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CoeAbsNormUnitsPrimeIdealUnit
import Definitions.hex_18.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFourierCosetIndValBall
import Definitions.hex_25.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SymplecticFourierGaussian
import Theorems.hex_22.hex_68.Thm_GlobalTheory_CompanionTheory_RSFT_Assemble_restrictedTensor2_sum
import Theorems.hex_6e.hex_12.Thm_GlobalTheory_CompanionTheory_RSFT_Assemble_base_step
import Theorems.hex_e7.hex_92.Thm_GlobalTheory_CompanionTheory_RSFT_Assemble_exists_decomp
import Theorems.hex_c1.hex_2f.Thm_GlobalTheory_CompanionTheory_RSFT_Assemble_localFourierPi_sum
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_CompanionTheory_RSFT_Assemble_finiteFourier2_sum
import Theorems.hex_ef.hex_7d.Thm_GlobalTheory_CompanionTheory_RSFT_Assemble_cE_mem
import Theorems.hex_d7.hex_bf.Thm_GroundTheory_Automorphic_GodementSection_restrictedTensor2_mem
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_31.hex_f4.Thm_GroundTheory_Global_continuous_localAdelicChar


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
theorem _root_.solution (hB : B0) (S : Finset Pl) (Ψ : ∀ v : S, (Fin 2 → Qv v.1) → ℂ) (hΨ : ∀ v, SB (Ψ v)) :
    Adele2.finiteFourier2 ℚ (restrictedTensor2 S Ψ) =
      restrictedTensor2 S fun v => localFourierPi (localAdelicChar ℚ v.1) (Ψ v) := by
  choose N s hs using fun v => exists_decomp (hΨ v)
  have hc : ∀ v : Pl, Continuous (localAdelicChar ℚ v) := fun v => continuous_localAdelicChar v
  have e1 := restrictedTensor2_sum S s (fun v a => Ψ v a) (fun v a => cE (N v) a)
  have e2 := restrictedTensor2_sum S s (fun v a => Ψ v a)
    (fun v a => localFourierPi (localAdelicChar ℚ v.1) (cE (N v) a))
  have h1 : (fun v => ∑ a ∈ s v, Ψ v a • cE (N v) a) = Ψ := funext fun v => (hs v).symm
  have h2 : (fun v => ∑ a ∈ s v, Ψ v a • localFourierPi (localAdelicChar ℚ v.1) (cE (N v) a)) =
      fun v => localFourierPi (localAdelicChar ℚ v.1) (Ψ v) := by
    funext v
    rw [← localFourierPi_sum (hc v.1), ← hs v]
  rw [h1] at e1
  rw [h2] at e2
  rw [e2, e1, finiteFourier2_sum _ _ _ fun p => GodementSection.restrictedTensor2_mem S fun v => cE_mem _ _]
  exact Finset.sum_congr rfl fun p _ => by rw [base_step hB]
end GlobalTheory.CompanionTheory.RSFT.Assemble
