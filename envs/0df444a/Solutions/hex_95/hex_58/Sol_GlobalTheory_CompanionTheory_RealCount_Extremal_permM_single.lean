-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RealCount.Extremal.permM_single
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T18:08:26.339234+00:00
-- url     : https://prove2.me/submissions/10cbd328-1828-4753-a527-2b18a10901c1

import Mathlib
import Definitions.hex_62.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsCliff
import Definitions.hex_c0.hex_1d.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_HighestWeights_PRVComponents_TensorActionLieRelations
import Definitions.hex_4f.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsHighestWeightModule
import Theorems.hex_a5.hex_5a.Thm_GlobalTheory_CompanionTheory_RealCount_Extremal_permM_mul_single
import Theorems.hex_90.hex_a0.Thm_GlobalTheory_CompanionTheory_RealCount_Extremal_single_mul_permM

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped InnerProductSpace
open PositivityTheory.RgBcC PositivityTheory.RgBcC.Real PositivityTheory.RgBcC.RealD GlobalTheory.CompanionTheory.RealCount
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RealCount GlobalTheory.CompanionTheory.RealCount.Extremal
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.RealCount.Extremal
theorem _root_.solution (w : Equiv.Perm (Fin n)) (c d : Fin n) :
    permM w * Matrix.single c d (1 : ℂ) * (permM w)ᴴ = Matrix.single (w c) (w d) 1 := by
  rw [permM_conjTranspose, permM_mul_single, single_mul_permM, inv_inv]
end GlobalTheory.CompanionTheory.RealCount.Extremal
