-- Prove2me | solution 2 for GlobalTheory.T.unipotent_box_moved_by_gl
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:12:02.212357+00:00
-- url     : https://prove2.me/submissions/2e5646c8-9c4e-442a-b071-3fec6d0885a8

import Mathlib
import Definitions.hex_a6.hex_50.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentBoxMovedByGl
import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_f4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentBoxMovedByGlStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_a4.hex_1c.Thm_GlobalTheory_NormalCore_ColumnMove_exists_unipotent_move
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
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n d : ℕ) (i₀ : Fin n) (j₀ : Fin d) (ϖ : kˣ), IsUnif ϖ → ∀ (p₁ p₂ : Matrix (Fin n) (Fin d) k) (N : ℕ), 1 ≤ N → (∀ j, p₁ i₀ j = if j = j₀ then 1 else 0) → (∀ i, i ≠ i₀ → p₁ i j₀ = 0) → (∀ i, p₂ i j₀ = 0) → ∀ x₁ ∈ ebox ϖ p₁ (scaledBoxRadiiAtEntry i₀ j₀ N), ∃ h : GL (Fin d) k, {Y : Matrix (Fin n) (Fin d) k | Y * h.1 ∈ ebox ϖ p₁ (baseCellRadiiAtEntry i₀ j₀ N)} = ebox ϖ x₁ (baseCellRadiiAtEntry i₀ j₀ N) ∧ {Y : Matrix (Fin n) (Fin d) k | Y * h.1 ∈ ebox ϖ p₂ (baseCellRadiiAtColumn j₀ N)} = ebox ϖ p₂ (baseCellRadiiAtColumn j₀ N) := by
  first | exact @GlobalTheory.NormalCore.ColumnMove.exists_unipotent_move | exact GlobalTheory.NormalCore.ColumnMove.exists_unipotent_move | (intros; apply GlobalTheory.NormalCore.ColumnMove.exists_unipotent_move <;> assumption)
end _root_.GlobalTheory.T
