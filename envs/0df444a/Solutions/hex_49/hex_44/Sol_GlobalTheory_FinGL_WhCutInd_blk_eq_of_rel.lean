-- Prove2me | solution 1 for GlobalTheory.FinGL.WhCutInd.blk_eq_of_rel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:48:07.030036+00:00
-- url     : https://prove2.me/submissions/104fd0b2-2c9b-4daa-bca5-c05264ec0bc8

import Mathlib
import Definitions.hex_d4.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SplitDoublingNBlock
import Definitions.hex_81.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsColReduced
import Definitions.hex_17.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEigenCoindMackeyDoubleCosetsStatement
import Definitions.hex_f1.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoindEigenEqBotOfRootInUnipotentRadicalStatement
import Definitions.hex_e6.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoindEigenEqBotOfBlockCutCuspidalStatement
import Definitions.hex_3a.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoindEigenSortingPermEqLeviWhittakerStatement
import Definitions.hex_f4.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DegenerateWhittakerDimParabolicInductionCuspidal
import Theorems.hex_97.hex_8b.Thm_GlobalTheory_FinGL_WhCutInd_pm_conj
import Theorems.hex_90.hex_a7.Thm_Formalism_L2_DIV_mem_blockTri


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FinGL GlobalTheory.FinGL.WhCutInd
open GlobalTheory.FinGL Formalism.L2.DIV Module
variable {F : Type} [Field F] {r : ℕ}
namespace GlobalTheory.FinGL.WhCutInd
theorem _root_.solution {b : Fin r → ℕ} {w w' : Equiv.Perm (Fin r)} {p u : GL (Fin r) F} (hp : p ∈ blockTri (κ := F) b)
    (hu : u ∈ unip F r) (e : p * pm F w = pm F w' * u) (c : Fin r) : b (w' c) = b (w c) := by
  have h1 : ∀ c, b (w' c) ≤ b (w c) := fun c => by
    by_contra hlt
    have h2 := pm_conj w' w p c c
    rw [mul_assoc, e, inv_mul_cancel_left, unip_diag hu, mem_blockTri.1 hp _ _ (not_le.1 hlt)] at h2
    exact one_ne_zero h2
  have h2 : ∑ c, b (w' c) = ∑ c, b (w c) := by
    rw [Equiv.sum_comp w' b, Equiv.sum_comp w b]
  exact (Finset.sum_eq_sum_iff_of_le fun c _ => h1 c).1 h2 c (Finset.mem_univ c)
end GlobalTheory.FinGL.WhCutInd
