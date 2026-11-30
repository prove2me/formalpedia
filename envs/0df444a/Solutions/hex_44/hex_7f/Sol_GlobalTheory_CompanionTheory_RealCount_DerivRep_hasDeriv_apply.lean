-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCount.DerivRep.hasDeriv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:32:59.886294+00:00
-- url     : https://prove2.me/submissions/c2fc6c46-a754-4bd7-bc85-d7637d9bacea

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_69.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneParameterDifferentiable
import Definitions.hex_e8.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupGeneratedByExp
import Definitions.hex_eb.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactLieAction
import Theorems.hex_28.hex_c9.Thm_GlobalTheory_CompanionTheory_RealCount_DerivRep_hasDeriv_dA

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
theorem _root_.solution (hρ : Continuous ρ) (X : (Mn n)) (hX : Xᴴ = -X) (w : H) :
    HasDerivAt (fun t : ℝ => ρ (eU X hX t) w) (dA ρ X hX w) 0 :=
  ((ContinuousLinearMap.apply ℂ H w).restrictScalars ℝ).hasFDerivAt.comp_hasDerivAt (0 : ℝ) (hasDeriv_dA hρ X hX)
end GlobalTheory.CompanionTheory.RealCount.DerivRep
