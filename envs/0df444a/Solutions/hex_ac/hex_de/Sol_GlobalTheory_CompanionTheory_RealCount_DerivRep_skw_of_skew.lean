-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCount.DerivRep.skw_of_skew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T18:23:23.107673+00:00
-- url     : https://prove2.me/submissions/ef6ca9cf-4c02-4c8a-a44d-0a74efedb616

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_69.hex_80.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_OneParameterDifferentiable
import Definitions.hex_e8.hex_da.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_GroupGeneratedByExp
import Definitions.hex_eb.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactLieAction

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
namespace GlobalTheory.CompanionTheory.RealCount.DerivRep
theorem _root_.solution {X : (Mn n)} (hX : Xᴴ = -X) : skw X = X := by
  rw [skw, hX, sub_neg_eq_add, ← two_smul ℂ, smul_smul]
  norm_num
end GlobalTheory.CompanionTheory.RealCount.DerivRep
