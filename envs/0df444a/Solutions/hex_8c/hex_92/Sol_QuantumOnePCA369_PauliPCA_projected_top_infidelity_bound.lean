-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.projected_top_infidelity_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T09:14:01.711156+00:00
-- url     : https://prove2.me/submissions/a56257cc-bf4f-4ea5-905d-f8e4afb31da0

import Mathlib
open Matrix
open scoped ComplexOrder
namespace QuantumOnePCA369.PauliPCA.RQaux
theorem rayleigh_bound {ι : Type*} [Fintype ι] [DecidableEq ι] (ψ ϕ : ι → ℂ) (lam N Δ q : ℝ)
    (ν : Matrix ι ι ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (hϕ : star ϕ ⬝ᵥ ϕ = 1) (hν : ν.PosSemidef)
    (h0 : star ψ ⬝ᵥ (ν *ᵥ ψ) = 0)
    (hN : ∀ y : ι → ℂ, (star y ⬝ᵥ (ν *ᵥ y)).re ≤ N * (star y ⬝ᵥ y).re) :
    (star ϕ ⬝ᵥ (((lam : ℂ) • vecMulVec ψ (star ψ) + ν) *ᵥ ϕ)).re ≤
        lam * Complex.normSq (star ψ ⬝ᵥ ϕ) + N * (1 - Complex.normSq (star ψ ⬝ᵥ ϕ)) ∧
      Complex.normSq (star ψ ⬝ᵥ ϕ) ≤ 1 ∧
      (lam * q ≤ (star ϕ ⬝ᵥ (((lam : ℂ) • vecMulVec ψ (star ψ) + ν) *ᵥ ϕ)).re →
        0 < Δ → Δ ≤ lam - N → Δ * (1 - Complex.normSq (star ψ ⬝ᵥ ϕ)) ≤ lam * (1 - q)) := by
  have hνψ : ν *ᵥ ψ = 0 := (hν.dotProduct_mulVec_zero_iff ψ).1 h0
  have hνH : νᴴ = ν := hν.isHermitian.eq
  set α := star ψ ⬝ᵥ ϕ with hα
  have hϕψ : star ϕ ⬝ᵥ ψ = star α := by rw [hα, star_dotProduct]
  have hnorm : star α * α = (Complex.normSq α : ℂ) := by
    rw [Complex.normSq_eq_conj_mul_self]; rfl
  have hA : star ϕ ⬝ᵥ (vecMulVec ψ (star ψ) *ᵥ ϕ) = star α * α := by
    have : vecMulVec ψ (star ψ) *ᵥ ϕ = α • ψ := by
      ext i; simp [mulVec, dotProduct, vecMulVec, hα, Finset.mul_sum, mul_comm, mul_left_comm]
    rw [this, dotProduct_smul, hϕψ, smul_eq_mul, mul_comm]
  set y := ϕ - α • ψ with hy
  have hνy : ν *ᵥ y = ν *ᵥ ϕ := by
    rw [hy, mulVec_sub, mulVec_smul, hνψ, smul_zero, sub_zero]
  have hψνϕ : star ψ ⬝ᵥ (ν *ᵥ ϕ) = 0 := by
    rw [dotProduct_mulVec, ← hνH, ← star_mulVec, hνψ, star_zero, zero_dotProduct]
  have hB : star ϕ ⬝ᵥ (ν *ᵥ ϕ) = star y ⬝ᵥ (ν *ᵥ y) := by
    rw [hνy, hy, star_sub, sub_dotProduct, star_smul, smul_dotProduct, hψνϕ, smul_zero, sub_zero]
  have hC : star y ⬝ᵥ y = 1 - star α * α := by
    rw [hy, star_sub, star_smul, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
      smul_dotProduct, dotProduct_smul, dotProduct_smul, hϕ, hψ, hϕψ, ← hα]
    simp only [smul_eq_mul]; ring
  have hyy : (star y ⬝ᵥ y).re = 1 - Complex.normSq α := by
    rw [hC, hnorm]; simp
  have hy0 : 0 ≤ (star y ⬝ᵥ y).re := (Complex.nonneg_iff.1 (dotProduct_star_self_nonneg y)).1
  have hquad : (star ϕ ⬝ᵥ (((lam : ℂ) • vecMulVec ψ (star ψ) + ν) *ᵥ ϕ)).re =
      lam * Complex.normSq α + (star y ⬝ᵥ (ν *ᵥ y)).re := by
    rw [add_mulVec, dotProduct_add, smul_mulVec, dotProduct_smul, hA, hB, hnorm,
      Complex.add_re, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
  have h1 : (star ϕ ⬝ᵥ (((lam : ℂ) • vecMulVec ψ (star ψ) + ν) *ᵥ ϕ)).re ≤
      lam * Complex.normSq α + N * (1 - Complex.normSq α) := by
    rw [hquad, ← hyy]; linarith [hN y]
  have ha1 : Complex.normSq α ≤ 1 := by linarith
  refine ⟨h1, ha1, fun hq hΔ hΔN => ?_⟩
  have h2 : (lam - N) * (1 - Complex.normSq α) ≤ lam * (1 - q) := by nlinarith
  have h3 : Δ * (1 - Complex.normSq α) ≤ (lam - N) * (1 - Complex.normSq α) :=
    mul_le_mul_of_nonneg_right hΔN (by linarith)
  linarith
end QuantumOnePCA369.PauliPCA.RQaux
open Matrix in
theorem solution :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ψ ϕ : ι → ℂ) (lam N Δ q : ℝ) (ν : Matrix ι ι ℂ), star ψ ⬝ᵥ ψ = 1 → star ϕ ⬝ᵥ ϕ = 1 → ν.PosSemidef → star ψ ⬝ᵥ (ν *ᵥ ψ) = 0 → (∀ y : ι → ℂ, (star y ⬝ᵥ (ν *ᵥ y)).re ≤ N * (star y ⬝ᵥ y).re) → (star ϕ ⬝ᵥ (((lam : ℂ) • vecMulVec ψ (star ψ) + ν) *ᵥ ϕ)).re ≤ lam * Complex.normSq (star ψ ⬝ᵥ ϕ) + N * (1 - Complex.normSq (star ψ ⬝ᵥ ϕ)) ∧ Complex.normSq (star ψ ⬝ᵥ ϕ) ≤ 1 ∧ (lam * q ≤ (star ϕ ⬝ᵥ (((lam : ℂ) • vecMulVec ψ (star ψ) + ν) *ᵥ ϕ)).re → 0 < Δ → Δ ≤ lam - N → Δ * (1 - Complex.normSq (star ψ ⬝ᵥ ϕ)) ≤ lam * (1 - q)) := by
  intro ι _ _ ψ ϕ lam N Δ q ν hψ hϕ hν h0 hN
  exact QuantumOnePCA369.PauliPCA.RQaux.rayleigh_bound ψ ϕ lam N Δ q ν hψ hϕ hν h0 hN
