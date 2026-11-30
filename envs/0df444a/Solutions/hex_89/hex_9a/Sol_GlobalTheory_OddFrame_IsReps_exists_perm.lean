-- Prove2me | solution 1 for GlobalTheory.OddFrame.IsReps.exists_perm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:41:04.261518+00:00
-- url     : https://prove2.me/submissions/bbd1c7d6-5d28-4832-bd0d-7d4fd9205aaa

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Theorems.hex_29.hex_04.Thm_GlobalTheory_OddFrame_IsMF_coe_toMF
import Theorems.hex_75.hex_a2.Thm_GlobalTheory_OddFrame_IsCF_coe_toCF
import Theorems.hex_5c.hex_f7.Thm_GlobalTheory_OddFrame_IsMF_coe_toLevelOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.OddFrame.IsMF.coe_toMF
attribute [local simp] GlobalTheory.OddFrame.IsCF.coe_toCF
attribute [local simp] GlobalTheory.OddFrame.IsMF.coe_toLevelOne
section
noncomputable section
open UpperHalfPlane Filter
open scoped MatrixGroups ModularForm Manifold Topology
namespace GlobalTheory.OddFrame
private theorem exists_finite_residue_reps_mod_natCast {Γ : Subgroup SL(2, ℤ)} {x z y : SL(2, ℤ)}
    (h : ∃ γ ∈ Γ, x = γ * z ∨ x = -(γ * z)) : ∃ γ ∈ Γ, x * y = γ * (z * y) ∨ x * y = -(γ * (z * y)) := by
  obtain ⟨γ, hγ, h | h⟩ := h
  · exact ⟨γ, hγ, Or.inl (by rw [h, mul_assoc])⟩
  · exact ⟨γ, hγ, Or.inr (by rw [h, neg_mul, mul_assoc])⟩
private theorem exists_mem_mul_or_neg_mul_symm {Γ : Subgroup SL(2, ℤ)} {x z : SL(2, ℤ)}
    (h : ∃ γ ∈ Γ, x = γ * z ∨ x = -(γ * z)) : ∃ γ ∈ Γ, z = γ * x ∨ z = -(γ * x) := by
  obtain ⟨γ, hγ, h | h⟩ := h
  · exact ⟨γ⁻¹, Γ.inv_mem hγ, Or.inl (by rw [h, ← mul_assoc, inv_mul_cancel, one_mul])⟩
  · exact ⟨γ⁻¹, Γ.inv_mem hγ, Or.inr (by rw [h, mul_neg, ← mul_assoc, inv_mul_cancel, one_mul, neg_neg])⟩
private theorem exists_mem_mul_or_neg_mul_trans {Γ : Subgroup SL(2, ℤ)} {x z u : SL(2, ℤ)}
    (h₁ : ∃ γ ∈ Γ, x = γ * z ∨ x = -(γ * z)) (h₂ : ∃ γ ∈ Γ, z = γ * u ∨ z = -(γ * u)) :
    ∃ γ ∈ Γ, x = γ * u ∨ x = -(γ * u) := by
  obtain ⟨γ, hγ, h | h⟩ := h₁ <;> obtain ⟨δ, hδ, h' | h'⟩ := h₂
  · exact ⟨γ * δ, Γ.mul_mem hγ hδ, Or.inl (by rw [h, h', mul_assoc])⟩
  · exact ⟨γ * δ, Γ.mul_mem hγ hδ, Or.inr (by rw [h, h', mul_neg, mul_assoc])⟩
  · exact ⟨γ * δ, Γ.mul_mem hγ hδ, Or.inr (by rw [h, h', mul_assoc])⟩
  · exact ⟨γ * δ, Γ.mul_mem hγ hδ, Or.inl (by rw [h, h', mul_neg, neg_neg, mul_assoc])⟩
end GlobalTheory.OddFrame
end
end

set_option autoImplicit false
noncomputable section
open UpperHalfPlane Filter
open scoped MatrixGroups ModularForm Manifold Topology
open GlobalTheory GlobalTheory.OddFrame
namespace GlobalTheory.OddFrame
namespace IsReps
theorem _root_.solution {Γ : Subgroup SL(2, ℤ)} {r : ℕ} {s : Fin r → SL(2, ℤ)} (hs : IsReps Γ s)
    (y : SL(2, ℤ)) : ∃ π : Equiv.Perm (Fin r), ∀ i, ∃ γ ∈ Γ, s i * y = γ * s (π i) ∨ s i * y = -(γ * s (π i)) := by
  choose π γ hγ hπ using fun i => hs.1 (s i * y)
  have hinj : Function.Injective π := by
    intro i i' he
    have h1 : ∃ g ∈ Γ, s i * y = g * s (π i) ∨ s i * y = -(g * s (π i)) := ⟨γ i, hγ i, hπ i⟩
    have h2 : ∃ g ∈ Γ, s i' * y = g * s (π i) ∨ s i' * y = -(g * s (π i)) := by
      rw [he]; exact ⟨γ i', hγ i', hπ i'⟩
    obtain ⟨g, hg, h⟩ := exists_finite_residue_reps_mod_natCast (y := y⁻¹) (exists_mem_mul_or_neg_mul_trans h1 (exists_mem_mul_or_neg_mul_symm h2))
    simp only [mul_inv_cancel_right] at h
    exact hs.2 i i' g hg h
  exact ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.mp hinj), fun i => ⟨γ i, hγ i, hπ i⟩⟩
end IsReps
end GlobalTheory.OddFrame
