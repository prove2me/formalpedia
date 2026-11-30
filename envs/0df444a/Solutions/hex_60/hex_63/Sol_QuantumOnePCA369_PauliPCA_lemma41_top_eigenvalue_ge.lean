-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.lemma41_top_eigenvalue_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:14:47.560877+00:00
-- url     : https://prove2.me/submissions/513e6610-233f-41f8-9bd8-94992558847c

import Mathlib
import Theorems.hex_8c.hex_6b.Thm_QuantumOnePCA369_PauliPCA_hermitian_rayleigh_bounds
import Theorems.hex_8f.hex_20.Thm_QuantumOnePCA369_PauliPCA_projected_top_eigenvalue_lower
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace QuantumOnePCA369.PauliPCA.TLaux
open QuantumOnePCA369.PauliPCA
theorem top_ge {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ι → ℂ) (lam : ℝ) (ν P : Matrix ι ι ℂ)
    (hlam : 0 ≤ lam) (hν : ν.PosSemidef) (hPh : Pᴴ = P) (hPP : P * P = P)
    (hH : (P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P).IsHermitian)
    (h0 : 0 < Fintype.card ι) :
    lam * (star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ)).re ≤ hH.eigenvalues₀ ⟨0, h0⟩ := by
  set S : Matrix ι ι ℂ := (lam : ℂ) • vecMulVec ψ (star ψ) + ν
  have hS : S.PosSemidef := by
    refine Matrix.PosSemidef.add ?_ hν
    have h1 : (vecMulVec ψ (star ψ)).PosSemidef := Matrix.posSemidef_vecMulVec_self_star ψ
    exact h1.smul (by exact_mod_cast hlam)
  have hPSP : (P * S * P).PosSemidef := by
    have := hS.conjTranspose_mul_mul_same P
    rwa [hPh] at this
  have hμ : 0 ≤ hH.eigenvalues₀ ⟨0, h0⟩ := by
    have h := hPSP.eigenvalues_nonneg ((Fintype.equivOfCardEq (Fintype.card_fin _)) ⟨0, h0⟩)
    simpa [Matrix.IsHermitian.eigenvalues] using h
  obtain ⟨-, hlow⟩ := projected_top_eigenvalue_lower ψ lam (hH.eigenvalues₀ ⟨0, h0⟩) ν P hlam hν hPh hPP
  refine hlow (fun u => (hermitian_rayleigh_bounds _ hH h0 u).2.1) hμ
end QuantumOnePCA369.PauliPCA.TLaux
open Matrix in
open scoped ComplexOrder in
theorem solution :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (ψ : ι → ℂ) (lam : ℝ) (ν P : Matrix ι ι ℂ), 0 ≤ lam → ν.PosSemidef → Pᴴ = P → P * P = P → ∀ (hH : (P * ((lam : ℂ) • vecMulVec ψ (star ψ) + ν) * P).IsHermitian) (h0 : 0 < Fintype.card ι), lam * (star (P *ᵥ ψ) ⬝ᵥ (P *ᵥ ψ)).re ≤ hH.eigenvalues₀ ⟨0, h0⟩ := by
  intro ι _ _ ψ lam ν P hlam hν hPh hPP hH h0
  exact QuantumOnePCA369.PauliPCA.TLaux.top_ge ψ lam ν P hlam hν hPh hPP hH h0
