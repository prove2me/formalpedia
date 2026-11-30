-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Pos.hC_real
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:34:52.479129+00:00
-- url     : https://prove2.me/submissions/4f5829a9-db9a-4332-b31e-56b4b1faa01e

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_bd.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositivityStatement
import Theorems.hex_96.hex_db.Thm_GlobalTheory_CompanionTheory_Jp_Pos_hC_shift
import Theorems.hex_bb.hex_8f.Thm_GlobalTheory_CompanionTheory_Jp_Pos_iD_card_sub
import Theorems.hex_a8.hex_dc.Thm_GlobalTheory_CompanionTheory_Jp_Pos_fourier_nonneg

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
theorem _root_.solution (ψ₀ : AddChar k ℂ) (β : Matrix (Fin n) (Fin n) k) (r m : ℕ) (g : GL (Ix n) k) :
    ∃ x : ℝ, 0 ≤ x ∧ (starRingEnd ℂ) (hC ψ₀ β r g) * hC ψ₀ β m g = x := by
  obtain ⟨Y₀, V, W, h⟩ := iD_card_sub g
  have key : ∀ a, hC ψ₀ β a (g * nU Y₀) =
      ∑ Y : Matrix (Fin n) (Fin n) k, (starRingEnd ℂ) (ψ₀ (Matrix.trace (Y * β))) * (Nat.card (sV V W Y) : ℂ) ^ a := by
    intro a
    unfold hC
    refine Finset.sum_congr rfl fun Y _ => ?_
    rw [← h Y, mul_comm a, pow_mul]
    push_cast
    rfl
  obtain ⟨x, hx, ex, -⟩ := fourier_nonneg ψ₀ β V W r
  obtain ⟨y, hy, ey, -⟩ := fourier_nonneg ψ₀ β V W m
  refine ⟨x * y, mul_nonneg hx hy, ?_⟩
  have e1 := key r
  have e2 := key m
  rw [ex, hC_shift] at e1
  rw [ey, hC_shift] at e2
  have hu : (starRingEnd ℂ) (ψ₀ (Matrix.trace (Y₀ * β))) * ψ₀ (Matrix.trace (Y₀ * β)) = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, AddChar.norm_apply]
    simp
  have : ((x : ℂ)) * y = (starRingEnd ℂ) (hC ψ₀ β r g) * hC ψ₀ β m g := by
    have e1' := congrArg (starRingEnd ℂ) e1
    rw [Complex.conj_ofReal, map_mul] at e1'
    rw [← e1', ← e2]
    linear_combination ((starRingEnd ℂ) (hC ψ₀ β r g) * hC ψ₀ β m g) * hu
  push_cast
  exact this.symm
end GlobalTheory.CompanionTheory.Jp.Pos
