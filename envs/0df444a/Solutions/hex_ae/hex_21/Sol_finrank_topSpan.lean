-- Prove2me | solution 1 for finrank_topSpan
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:13:20.08534+00:00
-- url     : https://prove2.me/submissions/723db8f5-b52b-4ccb-b7e0-de6cc3e83719

module
public import Mathlib
public import Definitions.hex_c6.hex_9a.Def_RequestProject_MainBase

set_option autoImplicit true
@[expose] public section
public section
noncomputable section
open scoped InnerProductSpace
open Module
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
variable {n : ℕ} {T : F →ₗ[ℂ] F}
theorem _root_.solution (hT : T.IsSymmetric) (hn : finrank ℂ F = n) (k : Fin n) :
    finrank ℂ (topSpan hT hn k) = k.1 + 1 := by
  unfold topSpan
  rw [finrank_span_eq_card]
  · rw [Fintype.card_subtype]
    have : (Finset.univ.filter fun j : Fin n => j ≤ k) = Finset.Iic k := by ext; simp
    rw [this, Fin.card_Iic]
  · exact ((hT.eigenvectorBasis hn).orthonormal.linearIndependent).comp _ Subtype.val_injective
