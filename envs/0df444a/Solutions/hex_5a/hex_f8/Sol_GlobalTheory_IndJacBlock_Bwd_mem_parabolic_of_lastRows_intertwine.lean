-- Prove2me | solution 1 for GlobalTheory.IndJacBlock.Bwd.mem_parabolic_of_lastRows_intertwine
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:59:47.150589+00:00
-- url     : https://prove2.me/submissions/9c57025a-8a89-4162-b21f-0c9743c0bdb7

import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_4d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairInducedEquivProd
import Definitions.hex_40.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTwistInducedMemFullRankSpace
import Theorems.hex_be.hex_47.Thm_GlobalTheory_IndJacBlock_Bwd_pairPlace_val_zero
import Theorems.hex_c5.hex_7f.Thm_GlobalTheory_IndJacBlock_Bwd_pairPlace_val_one
import Theorems.hex_48.hex_1f.Thm_GlobalTheory_IndJacBlock_Bwd_lastRows_mul_apply
import Theorems.hex_b3.hex_7a.Thm_GlobalTheory_IndJacBlock_Bwd_mul_lastCols_apply_zero
import Theorems.hex_ba.hex_7a.Thm_GlobalTheory_IndJacBlock_block_size_pair_sum
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.IndJacBlock
noncomputable section
open GlobalTheory GlobalTheory.IndJacBlock GlobalTheory.IndJacBlock.Bwd
open GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.FullRankCoinv.IndTwist
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.IndJacBlock.Bwd
theorem _root_.solution {n d : ℕ} (hnd : n ≤ d) {b : GL (Fin d) k} {D : GL (Fin n) k}
    (hD : FullRankCoinv.Y0 k n d * b.1 = D.1 * FullRankCoinv.Y0 k n d) :
    b ∈ parab k (pairPlace (b2 n d) (block_size_pair_sum hnd)) := by
  rw [mem_parab_iff]
  intro a c i j hca
  fin_cases a <;> fin_cases c
  · exact absurd hca (by decide)
  · exact absurd hca (by decide)
  · have hj : ((pairPlace (b2 n d) (block_size_pair_sum hnd) ⟨0, j⟩ : Fin d) : ℕ) < d - n := by
      rw [pairPlace_val_zero]; exact j.2
    have h := congrFun (congrFun hD (show Fin n from i)) (pairPlace (b2 n d) (block_size_pair_sum hnd) ⟨0, j⟩)
    rw [lastRows_mul_apply hnd, mul_lastCols_apply_zero _ _ _ hj] at h
    rw [← h]
    exact congrArg (fun l => b.1 l _) (Fin.ext (pairPlace_val_one (b2 n d) (block_size_pair_sum hnd) i))
  · exact absurd hca (by decide)
end GlobalTheory.IndJacBlock.Bwd
