-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.lemma42_compressed_noise_opnorm
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:21:51.803989+00:00
-- url     : https://prove2.me/submissions/70c73a1a-0a48-410b-86e6-2644e8d990dd

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Theorems.hex_b0.hex_de.Thm_QuantumOnePCA369_PauliPCA_lemma42_complement_energy
import Theorems.hex_8c.hex_6b.Thm_QuantumOnePCA369_PauliPCA_hermitian_rayleigh_bounds
import Theorems.hex_be.hex_e5.Thm_QuantumOnePCA369_PauliPCA_hermitian_opnorm_le_of_rayleigh
import Theorems.hex_08.hex_6e.Thm_QuantumOnePCA369_PauliPCA_orth_projection_compression_opnorm
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace QuantumOnePCA369.PauliPCA.NBaux
open QuantumOnePCA369.PauliPCA
lemma normSq2_eq {d : ℕ} (w : Fin d → ℂ) : normSq2 w = (star w ⬝ᵥ w).re := by
  simp [normSq2, dotProduct, Complex.re_sum, Complex.normSq_apply, Complex.mul_re]
lemma braket_eq {d : ℕ} (a b : Fin d → ℂ) : braket a b = star a ⬝ᵥ b := by
  simp [braket, dotProduct]
lemma rq_xi {d : ℕ} (hd : 0 < d) (ξ : Matrix (Fin d) (Fin d) ℂ) (hξ : ξ.IsHermitian) (x : Fin d → ℂ) :
    |(star x ⬝ᵥ (ξ *ᵥ x)).re| ≤ ‖ξ‖ * (star x ⬝ᵥ x).re := by
  have h0 : 0 < Fintype.card (Fin d) := by simpa using hd
  exact (Complex.abs_re_le_norm _).trans (hermitian_rayleigh_bounds ξ hξ h0 x).2.2
theorem noise_opnorm {d : ℕ} (lam : ℝ) (v : Fin d → ℂ) (ν ξ P : Matrix (Fin d) (Fin d) ℂ)
    (hlam : 0 ≤ lam) (hν : ν.PosSemidef) (hξ : ξ.IsHermitian)
    (hσ : (lam • vecMulVec v (star v) + ν + ξ).IsHermitian) (k : ℕ) (hk1 : 1 ≤ k) (hk : k < d)
    (hTop : IsTopKProj (lam • vecMulVec v (star v) + ν + ξ) P k) :
    ‖(1 - P) * ν * (1 - P)‖ ≤ ν.trace.re / k + 2 * ‖ξ‖ := by
  have hd : 0 < d := by omega
  have : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨hPP, hPh⟩ := hTop.1
  have hQh : (1 - P)ᴴ = 1 - P := by rw [conjTranspose_sub, conjTranspose_one, hPh]
  have hQQ : (1 - P) * (1 - P) = 1 - P := by
    rw [sub_mul, mul_sub, mul_sub, hPP, one_mul, mul_one, one_mul]; abel
  have hM : ((1 - P) * ν * (1 - P)).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [conjTranspose_mul, conjTranspose_mul, hQh, hν.isHermitian.eq, Matrix.mul_assoc]
  have htr : 0 ≤ ν.trace.re := (Complex.nonneg_iff.1 hν.trace_nonneg).1
  have hc0 : 0 ≤ ν.trace.re / k + 2 * ‖ξ‖ := by positivity
  apply hermitian_opnorm_le_of_rayleigh _ hM
  intro x
  set w := (1 - P) *ᵥ x with hw
  have hquad : star x ⬝ᵥ (((1 - P) * ν * (1 - P)) *ᵥ x) = star w ⬝ᵥ (ν *ᵥ w) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec, hw, star_mulVec, hQh]
  have hnn : 0 ≤ (star w ⬝ᵥ (ν *ᵥ w)).re :=
    (Complex.nonneg_iff.1 (hν.dotProduct_mulVec_nonneg w)).1
  rw [hquad, abs_of_nonneg hnn]
  have hPw : P *ᵥ w = 0 := by
    rw [hw, mulVec_mulVec, mul_sub, mul_one, hPP, sub_self, zero_mulVec]
  have hE := lemma42_complement_energy lam v ν ξ P hν hξ ‖ξ‖
    (fun y => (le_abs_self _).trans (rq_xi hd ξ hξ y)) hσ k hk1 hk hTop w hPw
  rw [braket_eq, normSq2_eq] at hE
  have hV : 0 ≤ (star w ⬝ᵥ (vecMulVec v (star v) *ᵥ w)).re :=
    (Complex.nonneg_iff.1 ((posSemidef_vecMulVec_self_star v).dotProduct_mulVec_nonneg w)).1
  have hsplit : (star w ⬝ᵥ ((lam • vecMulVec v (star v) + ν + ξ) *ᵥ w)).re =
      lam * (star w ⬝ᵥ (vecMulVec v (star v) *ᵥ w)).re + (star w ⬝ᵥ (ν *ᵥ w)).re +
        (star w ⬝ᵥ (ξ *ᵥ w)).re := by
    rw [add_mulVec, add_mulVec, smul_mulVec, dotProduct_add, dotProduct_add, dotProduct_smul]
    simp [Complex.add_re]
  have hxi := rq_xi hd ξ hξ w
  have hww : (star w ⬝ᵥ w).re ≤ (star x ⬝ᵥ x).re := by
    have h1 : star w ⬝ᵥ w = star x ⬝ᵥ ((1 - P) *ᵥ x) := by
      rw [hw, dotProduct_mulVec, star_mulVec, hQh, vecMul_vecMul, hQQ]
      exact (dotProduct_mulVec _ _ _).symm
    have h2 := (hermitian_rayleigh_bounds (1 - P) (by unfold Matrix.IsHermitian; exact hQh)
      (by simpa using hd) x).2.2
    have h3 := (orth_projection_compression_opnorm P P (by unfold Matrix.IsHermitian; exact hPh) hPP).2.1
    have hx0 : 0 ≤ (star x ⬝ᵥ x).re := by
      have := (Complex.nonneg_iff.1 ((PosSemidef.one (n := Fin d) (R := ℂ)).dotProduct_mulVec_nonneg x)).1
      simpa using this
    rw [h1]
    calc (star x ⬝ᵥ ((1 - P) *ᵥ x)).re ≤ ‖star x ⬝ᵥ ((1 - P) *ᵥ x)‖ := Complex.re_le_norm _
      _ ≤ ‖1 - P‖ * (star x ⬝ᵥ x).re := h2
      _ ≤ 1 * (star x ⬝ᵥ x).re := by gcongr
      _ = (star x ⬝ᵥ x).re := one_mul _
  have hw0 : 0 ≤ (star w ⬝ᵥ w).re := by
    have := (Complex.nonneg_iff.1 ((PosSemidef.one (n := Fin d) (R := ℂ)).dotProduct_mulVec_nonneg w)).1
    simpa using this
  have hξn : 0 ≤ ‖ξ‖ := norm_nonneg _
  have hmain : (star w ⬝ᵥ (ν *ᵥ w)).re ≤ (ν.trace.re / k + 2 * ‖ξ‖) * (star w ⬝ᵥ w).re := by
    have := abs_le.1 hxi
    nlinarith [mul_nonneg hlam hV]
  exact hmain.trans (mul_le_mul_of_nonneg_left hww hc0)
end QuantumOnePCA369.PauliPCA.NBaux
open Matrix QuantumOnePCA369.PauliPCA in
open scoped Matrix.Norms.L2Operator ComplexOrder in
theorem solution :
    ∀ {d : ℕ} (lam : ℝ) (v : Fin d → ℂ) (ν ξ P : Matrix (Fin d) (Fin d) ℂ), 0 ≤ lam → ν.PosSemidef → ξ.IsHermitian → (lam • vecMulVec v (star v) + ν + ξ).IsHermitian → ∀ (k : ℕ), 1 ≤ k → k < d → IsTopKProj (lam • vecMulVec v (star v) + ν + ξ) P k → ‖(1 - P) * ν * (1 - P)‖ ≤ ν.trace.re / k + 2 * ‖ξ‖ := by
  intro d lam v ν ξ P hlam hν hξ hσ k hk1 hk hTop
  exact QuantumOnePCA369.PauliPCA.NBaux.noise_opnorm lam v ν ξ P hlam hν hξ hσ k hk1 hk hTop
