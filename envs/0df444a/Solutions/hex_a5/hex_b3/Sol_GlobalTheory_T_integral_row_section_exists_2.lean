-- Prove2me | solution 2 for GlobalTheory.T.integral_row_section_exists
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T23:25:58.458569+00:00
-- url     : https://prove2.me/submissions/b00d1aec-1e41-49c8-a3f7-873cbae3c70a

import Mathlib
import Definitions.hex_93.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRowSectionExists
import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_f8.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralRowSectionExistsStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_49.hex_24.Thm_GlobalTheory_NormalCore_UnipMove_exists_unip_move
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
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n d : ℕ) (i₀ : Fin n) (j₀ : Fin d) (ϖ : kˣ), IsUnif ϖ → ∀ (p₁ p₂ : Matrix (Fin n) (Fin d) k) (N : ℕ), 1 ≤ N → (∀ i j, valuation k (p₁ i j) ≤ 1) → (∀ j, p₁ i₀ j = if j = j₀ then 1 else 0) → (∀ i, i ≠ i₀ → p₁ i j₀ = 0) → (∀ i, p₂ i j₀ = 0) → (∃ S : Matrix (Fin d) (Fin n) k, (∀ j i, valuation k (S j i) ≤ 1) ∧ (∀ i, S j₀ i = 0) ∧ p₂ * S = 1) → ∀ x₁ ∈ box ϖ p₁ (fun _ => N), ∀ x₂ ∈ box ϖ p₂ (fun _ => N), ∃ (g : GL (Fin n) k) (h : GL (Fin d) k), gdet g = 1 ∧ {Y : Matrix (Fin n) (Fin d) k | (g.1)ᵀ * Y * h.1 ∈ ebox ϖ p₁ (baseCellRadiiAtEntry i₀ j₀ N)} = ebox ϖ x₁ (baseCellRadiiAtEntry i₀ j₀ N) ∧ {Y : Matrix (Fin n) (Fin d) k | Y * h.1 ∈ ebox ϖ p₂ (baseCellRadiiAtColumn j₀ N)} = ebox ϖ x₂ (baseCellRadiiAtColumn j₀ N) := by
  first | exact @GlobalTheory.NormalCore.UnipMove.exists_unip_move | exact GlobalTheory.NormalCore.UnipMove.exists_unip_move | (intros; apply GlobalTheory.NormalCore.UnipMove.exists_unip_move <;> assumption)
end _root_.GlobalTheory.T
