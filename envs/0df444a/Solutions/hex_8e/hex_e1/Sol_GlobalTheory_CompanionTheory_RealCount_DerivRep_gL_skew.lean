-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCount.DerivRep.gL_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T18:29:40.987176+00:00
-- url     : https://prove2.me/submissions/8167af46-1536-4c95-be4c-7ef18dc6e86e

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_69.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneParameterDifferentiable
import Definitions.hex_e8.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupGeneratedByExp
import Definitions.hex_eb.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactLieAction
import Theorems.hex_67.hex_ba.Thm_GlobalTheory_CompanionTheory_RealCount_DerivRep_dB_skew
import Theorems.hex_d0.hex_33.Thm_GlobalTheory_CompanionTheory_RealCount_DerivRep_dB_I

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset Filter Topology
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.DerivRep
variable {n : ℕ}
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℂ H] [FiniteDimensional ℂ H]
  (ρ : (Un n) →* (H →L[ℂ] H))
variable {ρ}
namespace GlobalTheory.CompanionTheory.RealCount.DerivRep
theorem _root_.solution (hρ : Continuous ρ) {X : (Mn n)} (hX : Xᴴ = -X) : gL hρ X = dA ρ X hX := by
  show dB hρ X - Complex.I • dB hρ (Complex.I • X) = _
  rw [dB_I hρ hX, smul_zero, sub_zero, dB_skew hρ hX]
end GlobalTheory.CompanionTheory.RealCount.DerivRep
