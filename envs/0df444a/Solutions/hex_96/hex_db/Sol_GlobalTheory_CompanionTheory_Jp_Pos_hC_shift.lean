-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Pos.hC_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:16:53.216145+00:00
-- url     : https://prove2.me/submissions/92b7b18c-2326-41aa-bcdc-1feac14e1c40

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_bd.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositivityStatement
import Theorems.hex_60.hex_56.Thm_GlobalTheory_CompanionTheory_Jp_Pos_nU_mul_nU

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
theorem _root_.solution (ψ₀ : AddChar k ℂ) (β : Matrix (Fin n) (Fin n) k) (a : ℕ) (g : GL (Ix n) k)
    (Y' : Matrix (Fin n) (Fin n) k) :
    hC ψ₀ β a (g * nU Y') = ψ₀ (Matrix.trace (Y' * β)) * hC ψ₀ β a g := by
  unfold hC
  rw [Finset.mul_sum]
  refine Fintype.sum_equiv (Equiv.addLeft Y') _ _ fun Y => ?_
  rw [Equiv.coe_addLeft, mul_assoc g, nU_mul_nU, ← mul_assoc]
  congr 1
  rw [← AddChar.map_neg_eq_conj, ← AddChar.map_neg_eq_conj, ← AddChar.map_add_eq_mul]
  congr 1
  rw [add_mul, Matrix.trace_add]
  ring
end GlobalTheory.CompanionTheory.Jp.Pos
