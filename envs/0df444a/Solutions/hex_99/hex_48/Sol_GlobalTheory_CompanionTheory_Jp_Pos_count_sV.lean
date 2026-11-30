-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Jp.Pos.count_sV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T15:08:18.46957+00:00
-- url     : https://prove2.me/submissions/f9eb710b-a31b-4b32-bb67-dd3201b3dbb2

import Mathlib
import Definitions.hex_db.hex_90.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_JpUnif
import Definitions.hex_bd.hex_59.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PositivityStatement
import Theorems.hex_77.hex_d0.Thm_GlobalTheory_CompanionTheory_Jp_Pos_card_lker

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
theorem _root_.solution (C D : Matrix (Fin n) (Fin n) k)
    (h : ∀ x : Fin n → k, x ᵥ* C = 0 → x ᵥ* D = 0 → x = 0)
    (hs : ∀ x₁ x₂ : Fin n → k, ∃ x : Fin n → k, x ᵥ* C = x₁ ᵥ* C ∧ x ᵥ* D = x₂ ᵥ* D)
    (Y : Matrix (Fin n) (Fin n) k) :
    Fintype.card k ^ (n - (D + C * Y).rank) =
      Nat.card (sV (LinearMap.range C.vecMulLinear) (LinearMap.range D.vecMulLinear) Y) := by
  rw [card_lker]
  have hx : ∀ x : Fin n → k, x ᵥ* (D + C * Y) = x ᵥ* D + (x ᵥ* C) ᵥ* Y := by
    intro x; rw [vecMul_add, vecMul_vecMul]
  refine Nat.card_eq_of_bijective
    (fun x => ⟨x.1 ᵥ* C, ⟨x.1, rfl⟩, ⟨-x.1, ?_⟩⟩) ⟨?_, ?_⟩
  · have := hx x.1
    rw [x.2] at this
    simp only [Matrix.vecMulLinear_apply, neg_vecMul]
    exact (neg_eq_of_add_eq_zero_right this.symm)
  · rintro ⟨x, hx0⟩ ⟨y, hy0⟩ hxy
    have hc : x ᵥ* C = y ᵥ* C := congrArg Subtype.val hxy
    have e1 := hx x
    have e2 := hx y
    rw [hx0] at e1
    rw [hy0] at e2
    have hd : x ᵥ* D = y ᵥ* D := by
      rw [hc] at e1
      have := e1.symm.trans e2
      exact add_right_cancel this
    have : x - y = 0 := h _ (by rw [sub_vecMul, hc, sub_self]) (by rw [sub_vecMul, hd, sub_self])
    exact Subtype.ext (sub_eq_zero.mp this)
  · rintro ⟨c, ⟨x₁, rfl⟩, ⟨x₂, hx₂⟩⟩
    obtain ⟨x, h1, h2⟩ := hs x₁ (-x₂)
    simp only [Matrix.vecMulLinear_apply] at hx₂ ⊢
    refine ⟨⟨x, ?_⟩, Subtype.ext h1⟩
    rw [hx, h1, h2, neg_vecMul, hx₂]
    simp
end GlobalTheory.CompanionTheory.Jp.Pos
