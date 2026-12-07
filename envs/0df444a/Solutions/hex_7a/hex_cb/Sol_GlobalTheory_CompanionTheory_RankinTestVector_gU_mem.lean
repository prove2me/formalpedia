-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RankinTestVector.gU_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T16:17:43.978881+00:00
-- url     : https://prove2.me/submissions/a7853367-5dda-4924-9caa-c8b2f0322e0f

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_d9.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerRightTranslation
import Definitions.hex_e8.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerWellDefined
import Definitions.hex_f1.hex_e8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerLinearity
import Definitions.hex_0c.hex_88.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformMultiplicityOne
import Theorems.hex_f3.hex_25.Thm_GlobalTheory_CompanionTheory_RankinTestVector_gU_eq_zero
import Theorems.hex_30.hex_e6.Thm_GlobalTheory_CompanionTheory_RankinTestVector_gU_add
import Theorems.hex_ca.hex_30.Thm_GroundTheory_LocalField_isLocallyConstant_of_add_valBall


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
theorem _root_.solution {μ : Fˣ →* ℂˣ} {n : ℕ} (hn : 1 ≤ n) (hk : unitFiltrationUnits F n ≤ μ.ker) :
    gU μ ∈ schwartzBruhat F := by
  refine ⟨isLocallyConstant_of_add_valBall (N := n) fun x h hh => gU_add hn hk x hh, ?_⟩
  refine HasCompactSupport.intro (isCompact_valBall 0) fun y hy => gU_eq_zero μ fun h => hy ?_
  rw [SetLike.mem_coe, mem_valBall_iff_le_ord h.1, h.2]
end GlobalTheory.CompanionTheory.RankinTestVector
