-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.davis_kahan_eigengap
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:40:32.806547+00:00
-- url     : https://prove2.me/submissions/3eaea3c6-d118-463c-ac6c-a55af3e09e2d

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Theorems.hex_cd.hex_61.Thm_QuantumOnePCA369_PauliPCA_davis_kahan_sin_theta
import Theorems.hex_26.hex_ca.Thm_QuantumOnePCA369_PauliPCA_top_eigvec_complement_rayleigh
open Matrix
namespace QuantumOnePCA369.PauliPCA.DG2aux
open QuantumOnePCA369.PauliPCA
lemma normSq2_eq {ι : Type} [Fintype ι] (w : ι → ℂ) : normSq2 w = (star w ⬝ᵥ w).re := by
  simp [normSq2, dotProduct, Complex.re_sum, Complex.normSq_apply, Complex.mul_re]
lemma braket_eq {ι : Type} [Fintype ι] (a b : ι → ℂ) : braket a b = star a ⬝ᵥ b := by
  simp [braket, dotProduct]
theorem dk_gap {ι : Type} [Fintype ι] [DecidableEq ι] (A ξ : Matrix ι ι ℂ) (φ ψhat : ι → ℂ)
    (hA : A.IsHermitian) (hξ : ξ.IsHermitian) (h1 : 1 < Fintype.card ι) (hφ : normSq2 φ = 1)
    (heig : A.mulVec φ = (hA.eigenvalues₀ ⟨0, by omega⟩ : ℂ) • φ)
    (hgap : hA.eigenvalues₀ ⟨1, h1⟩ < hA.eigenvalues₀ ⟨0, by omega⟩)
    (htop : IsTopEigvec (A + ξ) ψhat) :
    1 - Complex.normSq (braket ψhat φ) ≤
      4 * opNorm ξ ^ 2 / (hA.eigenvalues₀ ⟨0, by omega⟩ - hA.eigenvalues₀ ⟨1, h1⟩) ^ 2 := by
  have hφ0 : φ ≠ 0 := by
    rintro rfl; simp [normSq2] at hφ
  apply davis_kahan_sin_theta A ξ φ ψhat _ _ hA hξ hφ heig (sub_pos.2 hgap) _ htop
  intro y hy
  rw [braket_eq] at hy
  rw [braket_eq, normSq2_eq, sub_sub_cancel]
  exact top_eigvec_complement_rayleigh A hA h1 φ hφ0 heig hgap y hy
end QuantumOnePCA369.PauliPCA.DG2aux
open Matrix QuantumOnePCA369.PauliPCA in
theorem solution :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (A ξ : Matrix ι ι ℂ) (φ ψhat : ι → ℂ) (hA : A.IsHermitian), ξ.IsHermitian → ∀ (h1 : 1 < Fintype.card ι), normSq2 φ = 1 → A.mulVec φ = (hA.eigenvalues₀ ⟨0, by omega⟩ : ℂ) • φ → hA.eigenvalues₀ ⟨1, h1⟩ < hA.eigenvalues₀ ⟨0, by omega⟩ → IsTopEigvec (A + ξ) ψhat → 1 - Complex.normSq (braket ψhat φ) ≤ 4 * opNorm ξ ^ 2 / (hA.eigenvalues₀ ⟨0, by omega⟩ - hA.eigenvalues₀ ⟨1, h1⟩) ^ 2 := by
  intro ι _ _ A ξ φ ψhat hA hξ h1 hφ heig hgap htop
  exact QuantumOnePCA369.PauliPCA.DG2aux.dk_gap A ξ φ ψhat hA hξ h1 hφ heig hgap htop
