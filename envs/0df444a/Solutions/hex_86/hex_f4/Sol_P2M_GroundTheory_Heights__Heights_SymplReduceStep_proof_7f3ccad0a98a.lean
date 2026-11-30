-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_SymplReduceStep_proof_7f3ccad0a98a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T05:29:10.94838+00:00
-- url     : https://prove2.me/submissions/635bc779-6a07-4ba8-91ee-a59b2b04b693

import Mathlib
import Definitions.hex_61.hex_c9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsSympl
import Definitions.hex_0e.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PSymplReduceStep
import Theorems.hex_92.hex_95.Thm_P2M_GroundTheory_Heights__Heights_PSymplReduceStep_symplExt_map_f6dcba10a721
import Theorems.hex_f5.hex_20.Thm_P2M_GroundTheory_Heights__Heights_PSymplReduceStep_schur_toBlocks_d38a87579c3a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open Matrix
noncomputable section
namespace GroundTheory.Heights₂.Heights
namespace SymplReduceStep
theorem _root_.solution (h1 : SymplExtMem.Statement) (h2 : SymplReduceConj.Statement)
    (h3 : SymplDetSchur.Statement) : SymplReduceStep.Statement := by
  intro n H Q hH hQ
  refine ⟨symplExt 1 0 0 1 Q, h1 ℤ n 1 0 0 1 Q (by norm_num) hQ, ?_⟩
  obtain ⟨he, hred⟩ := h2 n H (Q.map (Int.cast : ℤ → ℝ))
  rw [symplGram, PSymplReduceStep.symplExt_map]
  generalize symplExt 1 0 0 1 (Q.map (Int.cast : ℤ → ℝ)) * H *
    (symplExt 1 0 0 1 (Q.map (Int.cast : ℤ → ℝ)))ᵀ = K at he hred ⊢
  refine ⟨he, ?_⟩
  have hk0 : K.toBlocks₁₁ 0 0 = H (Sum.inl 0) (Sum.inl 0) := he
  rw [h3 n K.toBlocks₁₁ (hk0 ▸ hH), PSymplReduceStep.schur_toBlocks, hred, hk0]
  rfl
end SymplReduceStep
end GroundTheory.Heights₂.Heights
