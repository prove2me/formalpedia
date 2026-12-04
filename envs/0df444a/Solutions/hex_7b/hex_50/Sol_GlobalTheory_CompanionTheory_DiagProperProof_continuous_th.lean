-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DiagProperProof.continuous_th
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T20:21:58.934492+00:00
-- url     : https://prove2.me/submissions/96270f6c-4ed1-4913-b5d8-60991e879ce4

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_57.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCompactOfBounded
import Theorems.hex_15.hex_f6.Thm_GlobalTheory_CompanionTheory_DiagProperProof_th_val
import Theorems.hex_65.hex_0e.Thm_GlobalTheory_CompanionTheory_DiagProperProof_th_inv_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix Polynomial PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DiagProperProof
variable {n : ℕ}
local notation "θ" => thetaR (starRingEnd ℂ) _
namespace GlobalTheory.CompanionTheory.DiagProperProof
theorem _root_.solution : Continuous (fun g : GL (Fin n) ℂ => θ g) := by
  rw [Units.continuous_iff]
  constructor
  · have : (Units.val ∘ fun g : GL (Fin n) ℂ => θ g) = fun g => ((g⁻¹ : GL (Fin n) ℂ).val)ᴴ := by
      funext g; exact th_val g
    rw [this]
    exact (Units.continuous_coe_inv).matrix_conjTranspose
  · have : (fun g : GL (Fin n) ℂ => ((θ g)⁻¹ : GL (Fin n) ℂ).val) = fun g => (g.val)ᴴ := by
      funext g; exact th_inv_val g
    show Continuous (fun g : GL (Fin n) ℂ => ((θ g)⁻¹ : GL (Fin n) ℂ).val)
    rw [this]
    exact Units.continuous_val.matrix_conjTranspose
end GlobalTheory.CompanionTheory.DiagProperProof
