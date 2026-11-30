-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.hermitian_opnorm_le_of_rayleigh
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:18:58.356145+00:00
-- url     : https://prove2.me/submissions/71c4b392-dd0e-4ce2-aa63-bf64bc614b20

import Mathlib
import Theorems.hex_80.hex_a5.Thm_QuantumOnePCA369_PauliPCA_hermitian_opnorm_eq_max_abs_eigenvalue
open Matrix
open scoped Matrix.Norms.L2Operator
namespace QuantumOnePCA369.PauliPCA.ORaux
open QuantumOnePCA369.PauliPCA
theorem opnorm_le_of_rayleigh {n : Type} [Fintype n] [DecidableEq n] [Nonempty n]
    (M : Matrix n n ℂ) (hM : M.IsHermitian) (c : ℝ)
    (hc : ∀ x : n → ℂ, |(star x ⬝ᵥ (M *ᵥ x)).re| ≤ c * (star x ⬝ᵥ x).re) : ‖M‖ ≤ c := by
  obtain ⟨-, i, hi⟩ := hermitian_opnorm_eq_max_abs_eigenvalue M hM
  set e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
  have hei : hM.eigenvalues₀ i = hM.eigenvalues (e i) := by
    simp [Matrix.IsHermitian.eigenvalues, e]
  set b := hM.eigenvectorBasis (e i)
  have hval := hM.eigenvalues_eq (e i)
  have hnorm : (star ⇑b ⬝ᵥ ⇑b).re = 1 := by
    have h1 : ‖b‖ = 1 := hM.eigenvectorBasis.orthonormal.1 (e i)
    have h2 : ‖b‖ ^ 2 = (star (WithLp.ofLp b) ⬝ᵥ WithLp.ofLp b).re := by
      rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rfl
    rw [h1] at h2
    simpa using h2.symm
  have := hc ⇑b
  rw [hnorm, mul_one] at this
  rw [hi, hei, hval]
  exact this
end QuantumOnePCA369.PauliPCA.ORaux
open Matrix in
open scoped Matrix.Norms.L2Operator in
theorem solution :
    ∀ {n : Type} [Fintype n] [DecidableEq n] [Nonempty n] (M : Matrix n n ℂ), M.IsHermitian → ∀ c : ℝ, (∀ x : n → ℂ, |(star x ⬝ᵥ (M *ᵥ x)).re| ≤ c * (star x ⬝ᵥ x).re) → ‖M‖ ≤ c := by
  intro n _ _ _ M hM c hc
  exact QuantumOnePCA369.PauliPCA.ORaux.opnorm_le_of_rayleigh M hM c hc
