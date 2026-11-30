-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.pruning_loss_isometry_transfer
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T08:04:39.089134+00:00
-- url     : https://prove2.me/submissions/43cd27d5-4a57-4e55-8240-80168c968ada

import Mathlib
open Matrix
namespace QuantumOnePCA369.PauliPCA.ITaux
theorem pruning_transfer {n m k : Type*} [Fintype n] [DecidableEq n] [Fintype m]
    [DecidableEq m] [Fintype k] (Ut : Matrix n m ℂ) (V : Matrix m k ℂ)
    (hU : Utᴴ * Ut = 1) (ψ : n → ℂ) :
    (1 - (Ut * V) * (Ut * V)ᴴ) * (Ut * Utᴴ) = Ut * (1 - V * Vᴴ) * Utᴴ ∧
    star (((1 - (Ut * V) * (Ut * V)ᴴ) * (Ut * Utᴴ)) *ᵥ ψ) ⬝ᵥ
        (((1 - (Ut * V) * (Ut * V)ᴴ) * (Ut * Utᴴ)) *ᵥ ψ) =
      star ((1 - V * Vᴴ) *ᵥ (Utᴴ *ᵥ ψ)) ⬝ᵥ ((1 - V * Vᴴ) *ᵥ (Utᴴ *ᵥ ψ)) := by
  have hE : (1 - (Ut * V) * (Ut * V)ᴴ) * (Ut * Utᴴ) = Ut * (1 - V * Vᴴ) * Utᴴ := by
    rw [conjTranspose_mul]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one]
    have : Ut * V * (Vᴴ * Utᴴ) * (Ut * Utᴴ) = Ut * (V * Vᴴ) * Utᴴ := by
      calc Ut * V * (Vᴴ * Utᴴ) * (Ut * Utᴴ) = Ut * (V * Vᴴ) * (Utᴴ * Ut) * Utᴴ := by
            simp only [Matrix.mul_assoc]
        _ = Ut * (V * Vᴴ) * Utᴴ := by rw [hU, Matrix.mul_one]
    rw [this]
  refine ⟨hE, ?_⟩
  rw [hE]
  set u := (1 - V * Vᴴ) *ᵥ (Utᴴ *ᵥ ψ)
  have hw : (Ut * (1 - V * Vᴴ) * Utᴴ) *ᵥ ψ = Ut *ᵥ u := by
    simp only [u, Matrix.mulVec_mulVec, Matrix.mul_assoc]
  rw [hw, star_mulVec, ← dotProduct_mulVec, Matrix.mulVec_mulVec, hU, Matrix.one_mulVec]
end QuantumOnePCA369.PauliPCA.ITaux
open Matrix in
theorem solution :
    ∀ {n m k : Type} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m] [Fintype k] (Ut : Matrix n m ℂ) (V : Matrix m k ℂ), Utᴴ * Ut = 1 → ∀ (ψ : n → ℂ), (1 - (Ut * V) * (Ut * V)ᴴ) * (Ut * Utᴴ) = Ut * (1 - V * Vᴴ) * Utᴴ ∧ star (((1 - (Ut * V) * (Ut * V)ᴴ) * (Ut * Utᴴ)) *ᵥ ψ) ⬝ᵥ (((1 - (Ut * V) * (Ut * V)ᴴ) * (Ut * Utᴴ)) *ᵥ ψ) = star ((1 - V * Vᴴ) *ᵥ (Utᴴ *ᵥ ψ)) ⬝ᵥ ((1 - V * Vᴴ) *ᵥ (Utᴴ *ᵥ ψ)) := by
  intro n m k _ _ _ _ _ Ut V hU ψ
  exact QuantumOnePCA369.PauliPCA.ITaux.pruning_transfer Ut V hU ψ
