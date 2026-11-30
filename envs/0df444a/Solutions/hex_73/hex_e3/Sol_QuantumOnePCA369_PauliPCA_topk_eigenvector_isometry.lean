-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.topk_eigenvector_isometry
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:29:44.326418+00:00
-- url     : https://prove2.me/submissions/abfc6e48-20ad-4333-a07e-4a578fe534da

import Mathlib
open Matrix
namespace QuantumOnePCA369.PauliPCA.TQaux
theorem topk {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian)
    (k : ℕ) (hk : k ≤ Fintype.card n) :
    ∃ V : Matrix n (Fin k) ℂ, Vᴴ * V = 1 ∧
      A * V = V * Matrix.diagonal (fun j => ((hA.eigenvalues₀ (Fin.castLE hk j) : ℝ) : ℂ)) ∧
      (Vᴴ * A * V).trace.re = ∑ j : Fin k, hA.eigenvalues₀ (Fin.castLE hk j) := by
  set e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  set idx : Fin k → n := fun j => e (Fin.castLE hk j)
  have hidx : Function.Injective idx := e.injective.comp (Fin.castLE_injective hk)
  have hev : ∀ j, hA.eigenvalues (idx j) = hA.eigenvalues₀ (Fin.castLE hk j) := by
    intro j; simp [Matrix.IsHermitian.eigenvalues, idx, e]
  set b := hA.eigenvectorBasis
  set V : Matrix n (Fin k) ℂ := Matrix.of fun i j => (b (idx j)) i
  have hON := b.orthonormal
  have hVV : Vᴴ * V = 1 := by
    ext a c
    have hin : inner ℂ (b (idx a)) (b (idx c)) = if idx a = idx c then (1 : ℂ) else 0 := by
      rw [orthonormal_iff_ite] at hON; exact hON _ _
    rw [EuclideanSpace.inner_eq_star_dotProduct] at hin
    simp only [Matrix.mul_apply, conjTranspose_apply, V, of_apply, one_apply]
    have hif : (if idx a = idx c then (1 : ℂ) else 0) = if a = c then 1 else 0 := by
      by_cases h : a = c
      · simp [h]
      · simp [h, hidx.ne h]
    rw [← hif, ← hin, dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [mul_comm]
  have hAV : A * V = V * Matrix.diagonal (fun j => ((hA.eigenvalues₀ (Fin.castLE hk j) : ℝ) : ℂ)) := by
    ext i j
    have h := congrFun (hA.mulVec_eigenvectorBasis (idx j)) i
    simp only [mulVec, dotProduct, Pi.smul_apply] at h
    rw [mul_diagonal, Matrix.mul_apply]
    simp only [V, of_apply]
    rw [h, hev, Complex.real_smul, mul_comm]
  refine ⟨V, hVV, hAV, ?_⟩
  rw [Matrix.mul_assoc, hAV, ← Matrix.mul_assoc, hVV, Matrix.one_mul, trace_diagonal, Complex.re_sum]
  simp
end QuantumOnePCA369.PauliPCA.TQaux
open Matrix in
theorem solution :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (A : Matrix n n ℂ) (hA : A.IsHermitian) (k : ℕ) (hk : k ≤ Fintype.card n), ∃ V : Matrix n (Fin k) ℂ, Vᴴ * V = 1 ∧ A * V = V * Matrix.diagonal (fun j => ((hA.eigenvalues₀ (Fin.castLE hk j) : ℝ) : ℂ)) ∧ (Vᴴ * A * V).trace.re = ∑ j : Fin k, hA.eigenvalues₀ (Fin.castLE hk j) := by
  intro n _ _ A hA k hk
  exact QuantumOnePCA369.PauliPCA.TQaux.topk A hA k hk
