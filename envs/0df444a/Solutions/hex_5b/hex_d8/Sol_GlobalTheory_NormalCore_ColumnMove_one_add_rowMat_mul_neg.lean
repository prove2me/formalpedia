-- Prove2me | solution 1 for GlobalTheory.NormalCore.ColumnMove.one_add_rowMat_mul_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T18:39:21.97809+00:00
-- url     : https://prove2.me/submissions/d1aaa684-0766-406c-9898-1ec208c38b1d

import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_a6.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentBoxMovedByGl
import Theorems.hex_6e.hex_65.Thm_GlobalTheory_NormalCore_ColumnMove_rowMat_mul_rowMat
import Theorems.hex_b3.hex_05.Thm_GlobalTheory_NormalCore_ColumnMove_rowMat_neg
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
noncomputable section
open GlobalTheory GlobalTheory.NormalCore GlobalTheory.NormalCore.ColumnMove
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.NormalCore.ColumnMove
theorem _root_.solution {d : ℕ} (j₀ : Fin d) (b : Fin d → k) (hb : b j₀ = 0) :
    (1 + rowMat j₀ b) * (1 + rowMat j₀ (-b)) = 1 := by
  have h := rowMat_mul_rowMat j₀ (-b) b hb
  rw [rowMat_neg] at h ⊢
  rw [mul_add, add_mul, add_mul, one_mul, mul_one, one_mul, h]
  abel
end GlobalTheory.NormalCore.ColumnMove
