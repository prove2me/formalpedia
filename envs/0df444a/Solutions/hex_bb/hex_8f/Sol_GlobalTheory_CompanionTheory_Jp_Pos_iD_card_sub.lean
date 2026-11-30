-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Pos.iD_card_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:22:18.986057+00:00
-- url     : https://prove2.me/submissions/4f72fadf-4656-434d-843c-4d50f3201900

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_bd.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositivityStatement
import Theorems.hex_2b.hex_ea.Thm_GlobalTheory_CompanionTheory_Jp_Pos_lowerRightBlock_mul_unipotent
import Theorems.hex_ec.hex_48.Thm_GlobalTheory_CompanionTheory_Jp_Pos_lowerLeftBlock_mul_unipotent
import Theorems.hex_92.hex_af.Thm_GlobalTheory_CompanionTheory_Jp_Pos_lower_rows_indep
import Theorems.hex_99.hex_48.Thm_GlobalTheory_CompanionTheory_Jp_Pos_count_sV
import Theorems.hex_81.hex_b7.Thm_GlobalTheory_CompanionTheory_Jp_Pos_split_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Jp GlobalTheory.CompanionTheory.Jp.Pos
variable {k : Type} [Field k] [Fintype k] {n : ℕ}
namespace GlobalTheory.CompanionTheory.Jp.Pos
theorem _root_.solution (g : GL (Ix n) k) :
    ∃ Y₀ : Matrix (Fin n) (Fin n) k, ∃ V W : Submodule k (Fin n → k), ∀ Y : Matrix (Fin n) (Fin n) k,
      Fintype.card k ^ iD (g * nU Y₀ * nU Y) = Nat.card (sV V W Y) := by
  obtain ⟨Y₀, hY⟩ := split_exists (lowerLeftBlock g) (dBlk g)
  refine ⟨Y₀, LinearMap.range (lowerLeftBlock (g * nU Y₀)).vecMulLinear, LinearMap.range (dBlk (g * nU Y₀)).vecMulLinear, fun Y => ?_⟩
  rw [← count_sV _ _ (lower_rows_indep _)]
  · unfold iD
    rw [lowerRightBlock_mul_unipotent]
  · rw [lowerLeftBlock_mul_unipotent, lowerRightBlock_mul_unipotent]
    exact hY
end GlobalTheory.CompanionTheory.Jp.Pos
