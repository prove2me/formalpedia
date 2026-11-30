-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.lemma41_second_eigenvalue_le
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:16:43.174206+00:00
-- url     : https://prove2.me/submissions/38246439-0664-468a-83c9-4f8022d1e83d

import Mathlib
import Theorems.hex_31.hex_27.Thm_QuantumOnePCA369_PauliPCA_rank_one_shifted_weyl
import Theorems.hex_80.hex_a5.Thm_QuantumOnePCA369_PauliPCA_hermitian_opnorm_eq_max_abs_eigenvalue
import Theorems.hex_08.hex_6e.Thm_QuantumOnePCA369_PauliPCA_orth_projection_compression_opnorm
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace QuantumOnePCA369.PauliPCA.L2Eaux
open QuantumOnePCA369.PauliPCA
theorem second_le {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ι → ℂ) (lam : ℝ) (ν P : Matrix ι ι ℂ)
    (hν : ν.IsHermitian) (hPh : Pᴴ = P) (hPP : P * P = P)
    (hH : (P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P).IsHermitian)
    (h1 : 1 < Fintype.card ι) :
    hH.eigenvalues₀ ⟨1, h1⟩ ≤ ‖P * ν * P‖ ∧ ‖P * ν * P‖ ≤ ‖ν‖ := by
  have hB : (P * ν * P).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, hPh, hν.eq, Matrix.mul_assoc]
  have hcond : ∀ x : ι → ℂ, star (P *ᵥ ψ) ⬝ᵥ x = 0 →
      (star x ⬝ᵥ ((P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P) *ᵥ x)).re ≤
        (star x ⬝ᵥ ((P * ν * P) *ᵥ x)).re + 0 * (star x ⬝ᵥ x).re := by
    intro x hx
    have hx' : star ψ ⬝ᵥ (P *ᵥ x) = 0 := by
      rw [dotProduct_mulVec, ← hx, star_mulVec, hPh]
    have : (P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P) *ᵥ x = (P * ν * P) *ᵥ x := by
      rw [← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, add_mulVec,
        smul_mulVec, vecMulVec_mulVec, hx']
      simp
    rw [this]; simp
  have hw := rank_one_shifted_weyl _ _ hH hB (P *ᵥ ψ) 0 hcond 0 h1
  have h0 : 0 < Fintype.card ι := by omega
  have htop : hB.eigenvalues₀ ⟨0, h0⟩ ≤ ‖P * ν * P‖ := by
    have : Nonempty ι := Fintype.card_pos_iff.1 h0
    exact (le_abs_self _).trans ((hermitian_opnorm_eq_max_abs_eigenvalue _ hB).1 _)
  refine ⟨?_, ?_⟩
  · have := hw; simp only [add_zero] at this
    exact this.trans htop
  · exact (orth_projection_compression_opnorm P ν (by rw [Matrix.IsHermitian, hPh]) hPP).2.2.1
end QuantumOnePCA369.PauliPCA.L2Eaux
open Matrix in
open scoped Matrix.Norms.L2Operator in
theorem solution :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ι → ℂ) (lam : ℝ) (ν P : Matrix ι ι ℂ), ν.IsHermitian → Pᴴ = P → P * P = P → ∀ (hH : (P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P).IsHermitian) (h1 : 1 < Fintype.card ι), hH.eigenvalues₀ ⟨1, h1⟩ ≤ ‖P * ν * P‖ ∧ ‖P * ν * P‖ ≤ ‖ν‖ := by
  intro ι _ _ ψ lam ν P hν hPh hPP hH h1
  exact QuantumOnePCA369.PauliPCA.L2Eaux.second_le ψ lam ν P hν hPh hPP hH h1
