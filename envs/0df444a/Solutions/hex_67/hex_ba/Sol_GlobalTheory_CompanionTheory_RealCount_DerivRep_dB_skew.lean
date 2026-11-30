-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCount.DerivRep.dB_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:25:45.858078+00:00
-- url     : https://prove2.me/submissions/1795a751-3ce9-4566-92a6-f6c668ea3f9f

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_69.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneParameterDifferentiable
import Definitions.hex_e8.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupGeneratedByExp
import Definitions.hex_eb.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactLieAction
import Theorems.hex_ac.hex_de.Thm_GlobalTheory_CompanionTheory_RealCount_DerivRep_skw_of_skew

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
theorem _root_.solution (hρ : Continuous ρ) {X : (Mn n)} (hX : Xᴴ = -X) : dB hρ X = dA ρ X hX :=
  dA_congr ρ _ _ (skw_of_skew hX)
end GlobalTheory.CompanionTheory.RealCount.DerivRep
