-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.lemma42_eq3_inner_product_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T18:31:09.948522+00:00
-- url     : https://prove2.me/submissions/8e40d467-47b0-4e93-98e3-9384abc60019

import Mathlib
import Definitions.hex_b3.hex_2c.Def_QuantumOnePCA369_PauliPCA_Basic
import Theorems.hex_21.hex_4f.Thm_QuantumOnePCA369_PauliPCA_pruning_eq3
import Theorems.hex_b0.hex_de.Thm_QuantumOnePCA369_PauliPCA_lemma42_complement_energy
import Theorems.hex_8c.hex_6b.Thm_QuantumOnePCA369_PauliPCA_hermitian_rayleigh_bounds
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace QuantumOnePCA369.PauliPCA.IPaux
open QuantumOnePCA369.PauliPCA
lemma normSq2_eq {ι : Type} [Fintype ι] (w : ι → ℂ) : normSq2 w = (star w ⬝ᵥ w).re := by
  simp [normSq2, dotProduct, Complex.re_sum, Complex.normSq_apply, Complex.mul_re]
lemma braket_eq {ι : Type} [Fintype ι] (a b : ι → ℂ) : braket a b = star a ⬝ᵥ b := by
  simp [braket, dotProduct]
lemma eucl_norm {ι : Type} [Fintype ι] (x : ι → ℂ) :
    ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ = Real.sqrt (star x ⬝ᵥ x).re := by
  have h : ‖(WithLp.toLp 2 x : EuclideanSpace ℂ ι)‖ ^ 2 = (star x ⬝ᵥ x).re := by
    rw [@norm_sq_eq_re_inner ℂ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
    rfl
  rw [← h, Real.sqrt_sq (norm_nonneg _)]
lemma cs {ι : Type} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (a b : ι → ℂ) :
    ‖star a ⬝ᵥ (M *ᵥ b)‖ ≤ ‖M‖ * Real.sqrt (star a ⬝ᵥ a).re * Real.sqrt (star b ⬝ᵥ b).re := by
  set X : EuclideanSpace ℂ ι := WithLp.toLp 2 a
  set B : EuclideanSpace ℂ ι := WithLp.toLp 2 b
  set Y : EuclideanSpace ℂ ι := WithLp.toLp 2 (M *ᵥ b)
  have hin : star a ⬝ᵥ (M *ᵥ b) = inner ℂ X Y := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct_comm]
  have hY : ‖Y‖ ≤ ‖M‖ * ‖B‖ := l2_opNorm_mulVec M B
  rw [hin, ← eucl_norm a, ← eucl_norm b]
  calc ‖inner ℂ X Y‖ ≤ ‖X‖ * ‖Y‖ := norm_inner_le_norm X Y
    _ ≤ ‖X‖ * (‖M‖ * ‖B‖) := mul_le_mul_of_nonneg_left hY (norm_nonneg _)
    _ = ‖M‖ * ‖X‖ * ‖B‖ := by ring
theorem inner_bound {d : ℕ} (lam : ℝ) (v : Fin d → ℂ) (ν ξ P : Matrix (Fin d) (Fin d) ℂ)
    (hν : ν.PosSemidef) (hξ : ξ.IsHermitian)
    (hσ : (lam • vecMulVec v (star v) + ν + ξ).IsHermitian) (k : ℕ) (hk1 : 1 ≤ k) (hk : k < d)
    (hTop : IsTopKProj (lam • vecMulVec v (star v) + ν + ξ) P k) :
    (lam * (star v ⬝ᵥ v).re - ν.trace.re / k - ‖ξ‖) *
        (star ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v)).re ≤
      (‖(1 - P) * ν‖ + ‖ξ‖) * Real.sqrt (star v ⬝ᵥ v).re *
        Real.sqrt (star ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v)).re := by
  have hd : 0 < d := by omega
  have h0 : 0 < Fintype.card (Fin d) := by simpa using hd
  obtain ⟨hPP, hPh⟩ := hTop.1
  set Q : Matrix (Fin d) (Fin d) ℂ := 1 - P with hQdef
  have hQh : Qᴴ = Q := by rw [hQdef, conjTranspose_sub, conjTranspose_one, hPh]
  have hQQ : Q * Q = Q := by
    rw [hQdef, sub_mul, mul_sub, mul_sub, hPP, one_mul, mul_one, one_mul]; abel
  set S : Matrix (Fin d) (Fin d) ℂ := lam • vecMulVec v (star v) + ν + ξ with hSdef
  have hS' : (lam : ℂ) • vecMulVec v (star v) + ν + ξ = S := by
    rw [hSdef, Complex.coe_smul]
  set w := Q *ᵥ v with hw
  have hQw : Q *ᵥ w = w := by rw [hw, mulVec_mulVec, hQQ]
  have hPw : P *ᵥ w = 0 := by
    rw [hw, hQdef, mulVec_mulVec, mul_sub, mul_one, hPP, sub_self, zero_mulVec]
  have h3 := pruning_eq3 v lam ν ξ P k (by rw [hS']; exact hTop)
  rw [hS', ← hQdef] at h3
  have hpair := congrArg (fun z => (star w ⬝ᵥ z).re) h3
  have hstarw : ∀ z, star w ⬝ᵥ (Q *ᵥ z) = star w ⬝ᵥ z := by
    intro z
    rw [dotProduct_mulVec, hw, star_mulVec, hQh, vecMul_vecMul, hQQ]
  rw [dotProduct_sub, dotProduct_sub, Complex.sub_re, Complex.sub_re, dotProduct_smul,
    smul_eq_mul, Complex.re_ofReal_mul, normSq2_eq] at hpair
  have hT1 : star w ⬝ᵥ ((Q * S * Q) *ᵥ v) = star w ⬝ᵥ (S *ᵥ w) := by
    rw [← mulVec_mulVec, ← mulVec_mulVec, hstarw]
  rw [hT1] at hpair
  simp only [hstarw] at hpair
  have hvw : star w ⬝ᵥ v = star w ⬝ᵥ w := by rw [← hstarw v, ← hw]
  rw [hvw] at hpair
  have hE := lemma42_complement_energy lam v ν ξ P hν hξ ‖ξ‖
    (fun y => (Complex.re_le_norm _).trans (hermitian_rayleigh_bounds ξ hξ h0 y).2.2)
    hσ k hk1 hk hTop w hPw
  rw [braket_eq, normSq2_eq, ← hSdef] at hE
  have hν2 : (star w ⬝ᵥ (ν *ᵥ v)).re ≥ -(‖Q * ν‖ * Real.sqrt (star w ⬝ᵥ w).re *
      Real.sqrt (star v ⬝ᵥ v).re) := by
    have : star w ⬝ᵥ (ν *ᵥ v) = star w ⬝ᵥ ((Q * ν) *ᵥ v) := by
      rw [← mulVec_mulVec, hstarw]
    rw [this]
    have := cs (Q * ν) w v
    linarith [neg_abs_le (star w ⬝ᵥ ((Q * ν) *ᵥ v)).re, Complex.abs_re_le_norm (star w ⬝ᵥ ((Q * ν) *ᵥ v))]
  have hξ2 : (star w ⬝ᵥ (ξ *ᵥ v)).re ≥ -(‖ξ‖ * Real.sqrt (star w ⬝ᵥ w).re *
      Real.sqrt (star v ⬝ᵥ v).re) := by
    have := cs ξ w v
    linarith [neg_abs_le (star w ⬝ᵥ (ξ *ᵥ v)).re, Complex.abs_re_le_norm (star w ⬝ᵥ (ξ *ᵥ v))]
  linarith
end QuantumOnePCA369.PauliPCA.IPaux
open Matrix QuantumOnePCA369.PauliPCA in
open scoped Matrix.Norms.L2Operator ComplexOrder in
theorem solution :
    ∀ {d : ℕ} (lam : ℝ) (v : Fin d → ℂ) (ν ξ P : Matrix (Fin d) (Fin d) ℂ), ν.PosSemidef → ξ.IsHermitian → (lam • vecMulVec v (star v) + ν + ξ).IsHermitian → ∀ (k : ℕ), 1 ≤ k → k < d → IsTopKProj (lam • vecMulVec v (star v) + ν + ξ) P k → (lam * (star v ⬝ᵥ v).re - ν.trace.re / k - ‖ξ‖) * (star ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v)).re ≤ (‖(1 - P) * ν‖ + ‖ξ‖) * Real.sqrt (star v ⬝ᵥ v).re * Real.sqrt (star ((1 - P) *ᵥ v) ⬝ᵥ ((1 - P) *ᵥ v)).re := by
  intro d lam v ν ξ P hν hξ hσ k hk1 hk hTop
  exact QuantumOnePCA369.PauliPCA.IPaux.inner_bound lam v ν ξ P hν hξ hσ k hk1 hk hTop
