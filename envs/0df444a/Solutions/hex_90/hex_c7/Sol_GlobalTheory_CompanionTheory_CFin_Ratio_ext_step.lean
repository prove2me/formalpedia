-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.CFin.Ratio.ext_step
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T20:24:14.714692+00:00
-- url     : https://prove2.me/submissions/aed4f9d1-2e66-4ad7-9237-f3f97379f064

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_3e.hex_be.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabUpTo
import Definitions.hex_a4.hex_2b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DeepConeWeightRatioBound
import Theorems.hex_f5.hex_ba.Thm_GlobalTheory_CompanionTheory_CFin_Ratio_ext_of_lt
import Theorems.hex_57.hex_52.Thm_GlobalTheory_CompanionTheory_CFin_Ratio_ext_of_ge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.CompanionTheory.CFin
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CFin GlobalTheory.CompanionTheory.CFin.Ratio
variable {r : ℕ} {c t₁ : ℝ} {t : Fin r → ℝ}
namespace GlobalTheory.CompanionTheory.CFin.Ratio
theorem _root_.solution (ht : t ∈ cone r c) {j : ℕ} (hj : j < r) : c * ext t (j + 1) ≤ ext t j := by
  rw [ext_of_lt t hj]
  by_cases h : j + 1 < r
  · rw [ext_of_lt t h]
    exact ht.2.1 ⟨j, hj⟩ ⟨j + 1, h⟩ rfl
  · rw [ext_of_ge t (by omega), mul_one]
    exact ht.2.2 ⟨j, hj⟩ (by show j + 1 = r; omega)
end GlobalTheory.CompanionTheory.CFin.Ratio
