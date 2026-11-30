-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.CountRank.rank_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:28:03.650721+00:00
-- url     : https://prove2.me/submissions/55b04b36-9519-46c7-8755-e26789f621ea

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_3b.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CardRankCompletionSymmetry
import Theorems.hex_0a.hex_53.Thm_GlobalTheory_CompanionTheory_Jp_CountRank_card_rank_eq
import Theorems.hex_f8.hex_d3.Thm_GlobalTheory_CompanionTheory_Jp_CountRank_card_sub_symm
import Theorems.hex_0f.hex_7d.Thm_GlobalTheory_CompanionTheory_Jp_CountRank_card_matrix_rank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.CompanionTheory.Jp
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.CountRank
open Module
variable {k : Type} [Field k] [Fintype k]
namespace GlobalTheory.CompanionTheory.Jp.CountRank
theorem _root_.solution (k : Type) [Field k] [Fintype k] (n ρ : ℕ) (h : ρ ≤ n) :
    Nat.card {D : Matrix (Fin n) (Fin n) k // D.rank = ρ} *
        ∏ j ∈ Finset.range (n - ρ), (Fintype.card k ^ n - Fintype.card k ^ j) =
      Nat.card {D : Matrix (Fin n) (Fin n) k // D.rank = n - ρ} *
        ∏ j ∈ Finset.range ρ, (Fintype.card k ^ n - Fintype.card k ^ j) := by
  have hV : finrank k (Fin n → k) = n := Module.finrank_fin_fun k
  rw [card_matrix_rank, card_matrix_rank, card_rank_eq hV h, card_rank_eq hV (Nat.sub_le n ρ),
    Nat.sub_sub_self h, card_sub_symm hV ρ h]
  ring
end GlobalTheory.CompanionTheory.Jp.CountRank
