-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Pos.lower_rows_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:00:39.784743+00:00
-- url     : https://prove2.me/submissions/d7ea2faf-db7c-4702-9260-0952acbfde6e

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_bd.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositivityStatement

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
theorem _root_.solution (g : GL (Ix n) k) (x : Fin n → k) (hC' : x ᵥ* lowerLeftBlock g = 0) (hD : x ᵥ* dBlk g = 0) : x = 0 := by
  have hv : (Sum.elim 0 x : Ix n → k) ᵥ* g.1 = 0 := by
    funext j
    rcases j with j | j
    · have := congrFun hC' j
      simpa [vecMul, dotProduct, Fintype.sum_sum_type, lowerLeftBlock, toBlocks₂₁] using this
    · have := congrFun hD j
      simpa [vecMul, dotProduct, Fintype.sum_sum_type, dBlk, toBlocks₂₂] using this
  have h0 : (Sum.elim 0 x : Ix n → k) = 0 := by
    have h1 : (g.1 * (g⁻¹).1 : Matrix (Ix n) (Ix n) k) = 1 := by
      rw [← Units.val_mul]; simp
    calc (Sum.elim 0 x : Ix n → k) = (Sum.elim 0 x : Ix n → k) ᵥ* (g.1 * (g⁻¹).1) := by rw [h1, vecMul_one]
      _ = 0 := by rw [← vecMul_vecMul, hv, zero_vecMul]
  funext i
  simpa using congrFun h0 (Sum.inr i)
end GlobalTheory.CompanionTheory.Jp.Pos
