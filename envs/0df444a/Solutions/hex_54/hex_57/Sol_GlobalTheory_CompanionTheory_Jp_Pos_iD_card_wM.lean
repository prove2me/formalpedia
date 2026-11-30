-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Pos.iD_card_wM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:22:22.137047+00:00
-- url     : https://prove2.me/submissions/ccd8507f-fff1-44d5-af6c-ba39b8464596

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_bd.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositivityStatement
import Theorems.hex_2b.hex_ea.Thm_GlobalTheory_CompanionTheory_Jp_Pos_lowerRightBlock_mul_unipotent
import Theorems.hex_99.hex_48.Thm_GlobalTheory_CompanionTheory_Jp_Pos_count_sV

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
theorem _root_.solution (Y : Matrix (Fin n) (Fin n) k) :
    Fintype.card k ^ iD ((wM : GL (Ix n) k) * nU Y) = Nat.card (sV (⊤ : Submodule k (Fin n → k)) ⊥ Y) := by
  have hc : lowerLeftBlock (wM : GL (Ix n) k) = 1 := by simp [lowerLeftBlock, wM]
  have hd : dBlk (wM : GL (Ix n) k) = 0 := by simp [dBlk, wM]
  have h1 : LinearMap.range (1 : Matrix (Fin n) (Fin n) k).vecMulLinear = ⊤ := by
    rw [LinearMap.range_eq_top]
    exact fun x => ⟨x, by simp⟩
  have h0 : LinearMap.range (0 : Matrix (Fin n) (Fin n) k).vecMulLinear = ⊥ := by
    rw [LinearMap.range_eq_bot]
    ext x
    simp
  have := count_sV (1 : Matrix (Fin n) (Fin n) k) 0 (fun x h _ => by simpa using h)
    (fun x₁ x₂ => ⟨x₁, rfl, by simp⟩) Y
  rw [h1, h0] at this
  rw [← this]
  unfold iD
  rw [lowerRightBlock_mul_unipotent, hc, hd]
end GlobalTheory.CompanionTheory.Jp.Pos
