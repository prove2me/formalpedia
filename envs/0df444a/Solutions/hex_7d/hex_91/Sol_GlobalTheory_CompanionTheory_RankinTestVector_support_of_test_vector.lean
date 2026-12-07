-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinTestVector.support_of_test_vector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T15:04:21.599129+00:00
-- url     : https://prove2.me/submissions/23020564-8442-4e00-826d-b8d72be423c3

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_0c.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOne
import Theorems.hex_d0.hex_65.Thm_GlobalTheory_CompanionTheory_RankinTestVector_fB_ne
import Theorems.hex_3c.hex_5e.Thm_GlobalTheory_CompanionTheory_RankinTestVector_gU_ne

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3
open scoped ValuativeRel
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RankinTestVector
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
namespace GlobalTheory.CompanionTheory.RankinTestVector
theorem _root_.solution {n : ℕ} {μ : Fˣ →* ℂˣ} {r : Fin 2 → F} (h : phi0 n μ r ≠ 0) : Sup n r := by
  have h3 : fB n (r 0) ≠ 0 := left_ne_zero_of_mul h
  have h4 : gU μ (r 1) ≠ 0 := right_ne_zero_of_mul h
  exact ⟨fB_ne h3, gU_ne h4⟩
end GlobalTheory.CompanionTheory.RankinTestVector
