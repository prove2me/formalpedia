-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.projected_top_eigenvalue_lower
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:24:23.672452+00:00
-- url     : https://prove2.me/submissions/e2e41817-4f41-439a-85fa-ae4359e40f73

import Mathlib
open Matrix
open scoped ComplexOrder
namespace QuantumOnePCA369.PauliPCA.LLaux
theorem top_eig_lower {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ : ι → ℂ) (lam μ : ℝ)
    (ν P : Matrix ι ι ℂ) (hlam : 0 ≤ lam) (hν : ν.PosSemidef) (hPH : Pᴴ = P) (hPP : P * P = P) :
    lam * ((star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ)).re) ^ 2 ≤
        (star (P *ᵥ ψ) ⬝ᵥ ((P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P) *ᵥ (P *ᵥ ψ))).re ∧
      ((∀ u : ι → ℂ, (star u ⬝ᵥ ((P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P) *ᵥ u)).re ≤
          μ * (star u ⬝ᵥ u).re) → 0 ≤ μ →
        lam * (star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ)).re ≤ μ) := by
  set w := P *ᵥ ψ with hw
  set s := star w ⬝ᵥ w with hs
  have hPw : P *ᵥ w = w := by rw [hw, mulVec_mulVec, hPP]
  have hstarP : ∀ v : ι → ℂ, star v ⬝ᵥ (P *ᵥ w) = star (P *ᵥ v) ⬝ᵥ w := by
    intro v; rw [dotProduct_mulVec, ← hPH, ← star_mulVec, hPH]
  have hwP : ∀ v : ι → ℂ, star w ⬝ᵥ (P *ᵥ v) = star w ⬝ᵥ v := by
    intro v; rw [dotProduct_mulVec, ← hPH, ← star_mulVec, hPw]
  have hψw : star ψ ⬝ᵥ w = s := by rw [← hPw, hstarP]
  have hwψ : star w ⬝ᵥ ψ = star s := by rw [star_dotProduct, hψw]
  have hrank : vecMulVec ψ (star ψ) *ᵥ w = (star ψ ⬝ᵥ w) • ψ := by
    ext i; simp [mulVec, dotProduct, vecMulVec, Finset.mul_sum, mul_comm, mul_left_comm]
  have hquad : star w ⬝ᵥ ((P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P) *ᵥ w) =
      (lam : ℂ) * (star s * s) + star w ⬝ᵥ (ν *ᵥ w) := by
    rw [← mulVec_mulVec, hPw, ← mulVec_mulVec, hwP, add_mulVec, dotProduct_add, smul_mulVec,
      dotProduct_smul, hrank, dotProduct_smul, hψw, hwψ, smul_eq_mul, smul_eq_mul]
    ring
  have hν0 : 0 ≤ (star w ⬝ᵥ (ν *ᵥ w)).re :=
    (Complex.nonneg_iff.1 (hν.dotProduct_mulVec_nonneg w)).1
  have hss : (star s * s).re = Complex.normSq s := by
    rw [show star s = (starRingEnd ℂ) s from rfl, ← Complex.normSq_eq_conj_mul_self,
      Complex.ofReal_re]
  have hns : (s.re) ^ 2 ≤ Complex.normSq s := by
    rw [Complex.normSq_apply]; nlinarith [mul_self_nonneg s.im]
  have h1 : lam * (s.re) ^ 2 ≤
      (star w ⬝ᵥ ((P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P) *ᵥ w)).re := by
    rw [hquad, Complex.add_re, Complex.re_ofReal_mul, hss]
    nlinarith [mul_le_mul_of_nonneg_left hns hlam]
  refine ⟨h1, fun htop hμ => ?_⟩
  have h2 := htop w
  rw [← hs] at h2
  have hs0 : 0 ≤ s.re := (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg w)).1
  rcases hs0.eq_or_lt with h | h
  · rw [← h]; simp [hμ]
  · have : lam * s.re * s.re ≤ μ * s.re := by nlinarith
    exact le_of_mul_le_mul_right this h
end QuantumOnePCA369.PauliPCA.LLaux
open Matrix in
theorem solution :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ι → ℂ) (lam μ : ℝ) (ν P : Matrix ι ι ℂ), 0 ≤ lam → ν.PosSemidef → Pᴴ = P → P * P = P → lam * ((star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ)).re) ^ 2 ≤ (star (P *ᵥ ψ) ⬝ᵥ ((P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P) *ᵥ (P *ᵥ ψ))).re ∧ ((∀ u : ι → ℂ, (star u ⬝ᵥ ((P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P) *ᵥ u)).re ≤ μ * (star u ⬝ᵥ u).re) → 0 ≤ μ → lam * (star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ)).re ≤ μ) := by
  intro ι _ _ ψ lam μ ν P hlam hν hPH hPP
  exact QuantumOnePCA369.PauliPCA.LLaux.top_eig_lower ψ lam μ ν P hlam hν hPH hPP
