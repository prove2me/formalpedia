-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinSelbergRotation.sF_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T13:36:36.350407+00:00
-- url     : https://prove2.me/submissions/2b8995fe-aef2-4e63-bf91-cfe1860ac9d3

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_17.hex_fd.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixLocal
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_79.hex_56.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergLocalFirst
import Theorems.hex_8d.hex_d3.Thm_GlobalTheory_CompanionTheory_RankinSelbergRotation_sF_eq
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.R
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinSelbergRotation
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
variable [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RankinSelbergRotation
theorem _root_.solution {ψ : AddChar F Circle} (hψ : IsStd ψ) {φ : (Fin 2 → F) → ℂ} (hφ : SB φ) :
    SB (sF ψ φ) := by
  have h : GJMatrix.localFourierPi ψ φ ∈ GJMatrix.localSchwartzBruhatPi F :=
    GJMatrix.localFourierPi_mem hψ.1 hψ.2.1 hφ
  rw [sF_eq]
  exact ⟨h.1.comp_continuous rotHomeo.continuous, h.2.comp_homeomorph rotHomeo⟩
end GlobalTheory.CompanionTheory.RankinSelbergRotation
