-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.pure_state_block_top_eigvec
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T19:36:25.175246+00:00
-- url     : https://prove2.me/submissions/ff29b8e3-4788-4e69-a709-cba3068a5d66

import Mathlib
open Matrix
namespace QuantumOnePCA369.PauliPCA.PBKaux
lemma cs {β : Type} [Fintype β] (a w : β → ℂ) :
    Complex.normSq (star a ⬝ᵥ w) ≤ (star a ⬝ᵥ a).re * (star w ⬝ᵥ w).re := by
  have ha : (star a ⬝ᵥ a).re = ∑ i, ‖a i‖ ^ 2 := by
    simp [dotProduct, Complex.re_sum, Complex.sq_norm, Complex.normSq_apply]
  have hw : (star w ⬝ᵥ w).re = ∑ i, ‖w i‖ ^ 2 := by
    simp [dotProduct, Complex.re_sum, Complex.sq_norm, Complex.normSq_apply]
  have h1 : ‖star a ⬝ᵥ w‖ ≤ ∑ i, ‖a i‖ * ‖w i‖ := by
    unfold dotProduct
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    congr 1; ext i; simp
  have h2 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖a i‖) (fun i => ‖w i‖)
  rw [ha, hw, ← Complex.sq_norm]
  have h0 : 0 ≤ ‖star a ⬝ᵥ w‖ := norm_nonneg _
  calc ‖star a ⬝ᵥ w‖ ^ 2 ≤ (∑ i, ‖a i‖ * ‖w i‖) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ ≤ _ := h2
theorem pure_state_block_top_eigvec {α β : Type} [Fintype β] (ψ : α × β → ℂ) (s : α) :
    (Matrix.of fun i j => vecMulVec ψ (star ψ) (s, i) (s, j) : Matrix β β ℂ) =
        vecMulVec (fun i => ψ (s, i)) (star fun i => ψ (s, i)) ∧
      (Matrix.of fun i j => vecMulVec ψ (star ψ) (s, i) (s, j) : Matrix β β ℂ) *ᵥ (fun i => ψ (s, i)) =
        (star (fun i => ψ (s, i)) ⬝ᵥ (fun i => ψ (s, i))) • (fun i => ψ (s, i)) ∧
      ∀ w : β → ℂ,
        (star w ⬝ᵥ ((Matrix.of fun i j => vecMulVec ψ (star ψ) (s, i) (s, j) : Matrix β β ℂ) *ᵥ w)).re ≤
          (star (fun i => ψ (s, i)) ⬝ᵥ (fun i => ψ (s, i))).re * (star w ⬝ᵥ w).re := by
  set a : β → ℂ := fun i => ψ (s, i) with ha
  have h1 : (Matrix.of fun i j => vecMulVec ψ (star ψ) (s, i) (s, j) : Matrix β β ℂ) =
      vecMulVec a (star a) := by
    ext i j; simp [vecMulVec, a]
  refine ⟨h1, ?_, ?_⟩
  · rw [h1, vecMulVec_mulVec]
    ext i; simp [mul_comm]
  · intro w
    rw [h1, vecMulVec_mulVec]
    have h3 : star w ⬝ᵥ (MulOpposite.op (star a ⬝ᵥ w) • a) = (star w ⬝ᵥ a) * (star a ⬝ᵥ w) := by
      have : MulOpposite.op (star a ⬝ᵥ w) • a = (star a ⬝ᵥ w) • a := by ext; simp [mul_comm]
      rw [this, dotProduct_smul, smul_eq_mul, mul_comm]
    have h4 : star w ⬝ᵥ a = star (star a ⬝ᵥ w) := by rw [star_dotProduct]
    rw [h3, h4]
    have h5 : (star (star a ⬝ᵥ w) * (star a ⬝ᵥ w)).re = Complex.normSq (star a ⬝ᵥ w) := by
      rw [Complex.normSq_apply]; simp [Complex.mul_re]
    rw [h5]
    exact cs a w
end QuantumOnePCA369.PauliPCA.PBKaux
open Matrix in
theorem solution :
    ∀ {α β : Type} [Fintype β] (ψ : α × β → ℂ) (s : α), (Matrix.of fun i j => vecMulVec ψ (star ψ) (s, i) (s, j) : Matrix β β ℂ) = vecMulVec (fun i => ψ (s, i)) (star fun i => ψ (s, i)) ∧ (Matrix.of fun i j => vecMulVec ψ (star ψ) (s, i) (s, j) : Matrix β β ℂ) *ᵥ (fun i => ψ (s, i)) = (star (fun i => ψ (s, i)) ⬝ᵥ (fun i => ψ (s, i))) • (fun i => ψ (s, i)) ∧ ∀ w : β → ℂ, (star w ⬝ᵥ ((Matrix.of fun i j => vecMulVec ψ (star ψ) (s, i) (s, j) : Matrix β β ℂ) *ᵥ w)).re ≤ (star (fun i => ψ (s, i)) ⬝ᵥ (fun i => ψ (s, i))).re * (star w ⬝ᵥ w).re := by
  intro α β _ ψ s
  exact QuantumOnePCA369.PauliPCA.PBKaux.pure_state_block_top_eigvec ψ s
