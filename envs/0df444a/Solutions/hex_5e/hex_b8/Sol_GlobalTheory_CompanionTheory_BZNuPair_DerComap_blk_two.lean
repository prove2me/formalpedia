-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.BZNuPair.DerComap.blk_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T07:46:37.147598+00:00
-- url     : https://prove2.me/submissions/f7fcfe10-1dcd-437e-9fe4-ff81bf86d4f4

import Mathlib
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_1e.hex_27.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhitKerLeComapMap
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_StdMaxParabolicRadicalLeBlockUnipotentRadical
import Definitions.hex_e2.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WhittakerKernelPullbackJacquet
import Theorems.hex_77.hex_12.Thm_GlobalTheory_CompanionTheory_BZNuPair_DerComap_stdBlocks_zero_val
import Theorems.hex_bd.hex_f9.Thm_GlobalTheory_CompanionTheory_BZNuPair_DerComap_stdBlocks_one_val
import Theorems.hex_56.hex_6d.Thm_GlobalTheory_CompanionTheory_BZNuPair_DerComap_idx_cases

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir GlobalTheory.CompanionTheory.BZNuPair
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZNuPair GlobalTheory.CompanionTheory.BZNuPair.DerComap
variable {k : Type} [Field k] {N : ℕ} (d : Fin 2 → ℕ) (h : ∑ a, d a = N)
namespace GlobalTheory.CompanionTheory.BZNuPair.DerComap
theorem _root_.solution (i : Fin N) : blk (stdBlocks d h) i = if (i : ℕ) < d 0 then 0 else 1 := by
  rcases idx_cases d h i with ⟨a, rfl⟩ | ⟨a, rfl⟩
  · rw [blk_apply, stdBlocks_zero_val, if_pos a.2]
  · rw [blk_apply, stdBlocks_one_val, if_neg (by omega)]
end GlobalTheory.CompanionTheory.BZNuPair.DerComap
