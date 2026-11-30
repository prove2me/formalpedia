-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.spiked_model_spectrum
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:54:59.849736+00:00
-- url     : https://prove2.me/submissions/fc5af445-509a-4744-85ab-82f330f4ae93

import Mathlib
import Theorems.hex_8c.hex_92.Thm_QuantumOnePCA369_PauliPCA_projected_top_infidelity_bound
import Theorems.hex_8c.hex_6b.Thm_QuantumOnePCA369_PauliPCA_hermitian_rayleigh_bounds
import Theorems.hex_31.hex_27.Thm_QuantumOnePCA369_PauliPCA_rank_one_shifted_weyl
import Theorems.hex_80.hex_a5.Thm_QuantumOnePCA369_PauliPCA_hermitian_opnorm_eq_max_abs_eigenvalue
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace QuantumOnePCA369.PauliPCA.SPKaux
open QuantumOnePCA369.PauliPCA
theorem spectrum {n : Type} [Fintype n] [DecidableEq n] (ψ : n → ℂ) (lam : ℝ) (ν : Matrix n n ℂ)
    (hρ : ((lam : ℂ) • vecMulVec ψ (star ψ) + ν).IsHermitian) (h1 : 1 < Fintype.card n)
    (hψ : star ψ ⬝ᵥ ψ = 1) (hν : ν.PosSemidef) (hψν : star ψ ⬝ᵥ (ν *ᵥ ψ) = 0)
    (hlam : ‖ν‖ ≤ lam) :
    hρ.eigenvalues₀ ⟨0, by omega⟩ = lam ∧ hρ.eigenvalues₀ ⟨1, h1⟩ ≤ ‖ν‖ := by
  have h0 : 0 < Fintype.card n := by omega
  have : Nonempty n := Fintype.card_pos_iff.1 h0
  set ρ := (lam : ℂ) • vecMulVec ψ (star ψ) + ν
  have hmv : ∀ x : n → ℂ, ρ *ᵥ x = (lam : ℂ) • ((star ψ ⬝ᵥ x) • ψ) + ν *ᵥ x := by
    intro x
    simp only [ρ, add_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul]
  refine ⟨le_antisymm ?_ ?_, ?_⟩
  · 
    set e : Fin (Fintype.card n) ≃ n := Fintype.equivOfCardEq (Fintype.card_fin _)
    have hei : hρ.eigenvalues₀ ⟨0, h0⟩ = hρ.eigenvalues (e ⟨0, h0⟩) := by
      simp [Matrix.IsHermitian.eigenvalues, e]
    set b := hρ.eigenvectorBasis (e ⟨0, h0⟩)
    have hval := hρ.eigenvalues_eq (e ⟨0, h0⟩)
    have hb1 : star ⇑b ⬝ᵥ ⇑b = 1 := by
      have h1' : ‖b‖ = 1 := hρ.eigenvectorBasis.orthonormal.1 _
      have h2 : inner ℂ b b = star ⇑b ⬝ᵥ ⇑b := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
      rw [← h2, inner_self_eq_norm_sq_to_K, h1']; norm_num
    have hN : ∀ y : n → ℂ, (star y ⬝ᵥ (ν *ᵥ y)).re ≤ ‖ν‖ * (star y ⬝ᵥ y).re := fun y =>
      (Complex.re_le_norm _).trans (hermitian_rayleigh_bounds ν hν.isHermitian h0 y).2.2
    obtain ⟨hq1, hq2, -⟩ := projected_top_infidelity_bound ψ (⇑b) lam ‖ν‖ 1 0 ν hψ hb1 hν hψν hN
    rw [hei, hval]
    have : (star ⇑b ⬝ᵥ (ρ *ᵥ ⇑b)).re ≤ lam := by
      have hnn := Complex.normSq_nonneg (star ψ ⬝ᵥ ⇑b)
      nlinarith
    exact this
  · 
    have h := (hermitian_rayleigh_bounds ρ hρ h0 ψ).2.1
    rw [hmv, dotProduct_add, dotProduct_smul, dotProduct_smul, hψ, hψν] at h
    simpa [hψ] using h
  · have hcond : ∀ x : n → ℂ, star ψ ⬝ᵥ x = 0 →
        (star x ⬝ᵥ (ρ *ᵥ x)).re ≤ (star x ⬝ᵥ (ν *ᵥ x)).re + 0 * (star x ⬝ᵥ x).re := by
      intro x hx
      rw [hmv, hx]; simp
    have hw := rank_one_shifted_weyl ρ ν hρ hν.isHermitian ψ 0 hcond 0 h1
    have hν0 := (hermitian_opnorm_eq_max_abs_eigenvalue ν hν.isHermitian).1 ⟨0, h0⟩
    simp only [add_zero] at hw
    exact hw.trans ((le_abs_self _).trans hν0)
end QuantumOnePCA369.PauliPCA.SPKaux
open Matrix in
open scoped Matrix.Norms.L2Operator ComplexOrder in
theorem solution :
    ∀ {n : Type} [Fintype n] [DecidableEq n] (ψ : n → ℂ) (lam : ℝ) (ν : Matrix n n ℂ) (hρ : ((lam : ℂ) • vecMulVec ψ (star ψ) + ν).IsHermitian) (h1 : 1 < Fintype.card n), star ψ ⬝ᵥ ψ = 1 → ν.PosSemidef → star ψ ⬝ᵥ (ν *ᵥ ψ) = 0 → ‖ν‖ ≤ lam → hρ.eigenvalues₀ ⟨0, by omega⟩ = lam ∧ hρ.eigenvalues₀ ⟨1, h1⟩ ≤ ‖ν‖ := by
  intro n _ _ ψ lam ν hρ h1 hψ hν hψν hlam
  exact QuantumOnePCA369.PauliPCA.SPKaux.spectrum ψ lam ν hρ h1 hψ hν hψν hlam
