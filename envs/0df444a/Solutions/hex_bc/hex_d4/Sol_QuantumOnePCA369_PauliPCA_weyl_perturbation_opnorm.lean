-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.weyl_perturbation_opnorm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T14:11:23.643477+00:00
-- url     : https://prove2.me/submissions/ab2c5ea7-6590-4e11-868b-f564eb0afb6e

import Mathlib
import Theorems.hex_8c.hex_ac.Thm_QuantumOnePCA369_PauliPCA_hermitian_courant_fischer
import Theorems.hex_82.hex_1f.Thm_QuantumOnePCA369_PauliPCA_weyl_eigenvalue_inequality
open Matrix
open scoped Matrix.Norms.L2Operator
namespace QuantumOnePCA369.PauliPCA.WPaux
open QuantumOnePCA369.PauliPCA
variable {n : Type} [Fintype n] [DecidableEq n]
omit [DecidableEq n] in
lemma norm_sq_eq (x : EuclideanSpace ℂ n) :
    ‖x‖ ^ 2 = (star (WithLp.ofLp x) ⬝ᵥ WithLp.ofLp x).re := by
  rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  rfl
lemma rayleigh_le_norm (B : Matrix n n ℂ) (x : n → ℂ) :
    (star x ⬝ᵥ (B *ᵥ x)).re ≤ ‖B‖ * (star x ⬝ᵥ x).re := by
  set X : EuclideanSpace ℂ n := WithLp.toLp 2 x
  set Y : EuclideanSpace ℂ n := WithLp.toLp 2 (B *ᵥ x)
  have hin : star x ⬝ᵥ (B *ᵥ x) = inner ℂ X Y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hY : ‖Y‖ ≤ ‖B‖ * ‖X‖ := l2_opNorm_mulVec B X
  have hX : ‖X‖ ^ 2 = (star x ⬝ᵥ x).re := norm_sq_eq X
  rw [hin, ← hX]
  calc (inner ℂ X Y).re ≤ ‖inner ℂ X Y‖ := Complex.re_le_norm _
    _ ≤ ‖X‖ * ‖Y‖ := norm_inner_le_norm X Y
    _ ≤ ‖X‖ * (‖B‖ * ‖X‖) := mul_le_mul_of_nonneg_left hY (norm_nonneg _)
    _ = ‖B‖ * ‖X‖ ^ 2 := by ring
omit [DecidableEq n] in
lemma normsq_re_pos (x : n → ℂ) (hx0 : x ≠ 0) : 0 < (star x ⬝ᵥ x).re := by
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra h; push Not at h; exact hx0 (funext h)
  have : (star x ⬝ᵥ x).re = ∑ i, Complex.normSq (x i) := by
    simp [dotProduct, Complex.re_sum, Complex.normSq_apply, Complex.mul_re]
  rw [this]
  exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg _) ⟨i, Finset.mem_univ _, Complex.normSq_pos.2 hi⟩
lemma top_le_norm (B : Matrix n n ℂ) (hB : B.IsHermitian) (h0 : 0 < Fintype.card n) :
    hB.eigenvalues₀ ⟨0, h0⟩ ≤ ‖B‖ := by
  obtain ⟨-, ⟨V, hVdim, hV⟩⟩ := hermitian_courant_fischer B hB ⟨0, h0⟩
  have hne : V ≠ ⊥ := by
    intro h; rw [h, finrank_bot] at hVdim; simp at hVdim
  obtain ⟨x, hxV, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have h1 := hV x hxV
  have h2 := rayleigh_le_norm B x
  have hp := normsq_re_pos x hx0
  nlinarith
lemma eig_congr {M M' : Matrix n n ℂ} (h : M = M') (hM : M.IsHermitian) (hM' : M'.IsHermitian) :
    hM.eigenvalues₀ = hM'.eigenvalues₀ := by subst h; rfl
theorem weyl_perturbation (A ξ : Matrix n n ℂ) (hA : A.IsHermitian) (hξ : ξ.IsHermitian)
    (hAξ : (A + ξ).IsHermitian) (j : Fin (Fintype.card n)) :
    |hAξ.eigenvalues₀ j - hA.eigenvalues₀ j| ≤ ‖ξ‖ := by
  have h0 : 0 < Fintype.card n := lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hup := weyl_eigenvalue_inequality A ξ hA hξ hAξ j 0 (by simp)
  have hnξ : (-ξ).IsHermitian := hξ.neg
  have hsum : ((A + ξ) + -ξ).IsHermitian := by simpa using hA
  have hlo := weyl_eigenvalue_inequality (A + ξ) (-ξ) hAξ hnξ hsum j 0 (by simp)
  rw [eig_congr (by abel : (A + ξ) + -ξ = A) hsum hA] at hlo
  have t1 := top_le_norm ξ hξ h0
  have t2 := top_le_norm (-ξ) hnξ h0
  rw [norm_neg] at t2
  simp only [add_zero, Fin.eta] at hup hlo
  rw [abs_le]; constructor <;> linarith
end QuantumOnePCA369.PauliPCA.WPaux
open Matrix in
open scoped Matrix.Norms.L2Operator in
theorem solution :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (A ξ : Matrix n n ℂ) (hA : A.IsHermitian), ξ.IsHermitian → ∀ (hAξ : (A + ξ).IsHermitian) (j : Fin (Fintype.card n)), |hAξ.eigenvalues₀ j - hA.eigenvalues₀ j| ≤ ‖ξ‖ := by
  intro n _ _ A ξ hA hξ hAξ j
  exact QuantumOnePCA369.PauliPCA.WPaux.weyl_perturbation A ξ hA hξ hAξ j
