-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FourierPlane.exists_pure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:45:02.493652+00:00
-- url     : https://prove2.me/submissions/980f8d58-4d9a-4ffd-bd84-9adc7dd5572f

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_1f.hex_98.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PureTensorDecompositionLocal
import Definitions.hex_ea.hex_85.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalFunctionalEquationNinthHypothesis
import Theorems.hex_86.hex_fe.Thm_GlobalTheory_CompanionTheory_PureTensor_exists_pure_sum
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FourierPlane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
omit [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.FourierPlane
theorem _root_.solution {φ : (Fin 2 → F) → ℂ} (hφ : φ ∈ GodementSectionLocal.schwartzBruhat2 F) :
    ∃ (n : ℕ) (f g : Fin n → F → ℂ), (∀ i, f i ∈ schwartzBruhat F) ∧ (∀ i, g i ∈ schwartzBruhat F) ∧
      φ = fun y => ∑ i, f i (y 0) * g i (y 1) := by
  have hl : IsLocallyConstant fun p : F × F => φ ((Homeomorph.finTwoArrow (X := F)).symm p) :=
    hφ.1.comp_continuous (Homeomorph.finTwoArrow (X := F)).symm.continuous
  have hc : HasCompactSupport fun p : F × F => φ ((Homeomorph.finTwoArrow (X := F)).symm p) :=
    hφ.2.comp_homeomorph (Homeomorph.finTwoArrow (X := F)).symm
  obtain ⟨n, f, g, hf, hg, hfg⟩ := GlobalTheory.CompanionTheory.PureTensor.exists_pure_sum hl hc
  refine ⟨n, f, g, hf, hg, ?_⟩
  funext y
  rw [← hfg]
  congr 1
  ext j
  fin_cases j <;> rfl
end GlobalTheory.CompanionTheory.FourierPlane
