-- Prove2me | solution 1 for QuantumOnePCA369.PauliPCA.davis_kahan_noise_sharpness
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T20:38:25.014275+00:00
-- url     : https://prove2.me/submissions/1f32cf99-ca08-4726-81e3-f10294454565

import Mathlib
import Theorems.hex_be.hex_e5.Thm_QuantumOnePCA369_PauliPCA_hermitian_opnorm_le_of_rayleigh
open Matrix
open scoped Matrix.Norms.L2Operator ComplexOrder
namespace QuantumOnePCA369.PauliPCA.DKNaux
lemma eig_bound (A B C m x0 y0 x1 y1 : ℝ) (hB : 0 ≤ B) (hAC : 0 < A - C)
    (e0r : A * x0 + B * x1 = m * x0) (e0i : A * y0 + B * y1 = m * y0)
    (e1r : B * x0 + C * x1 = m * x1) (e1i : B * y0 + C * y1 = m * y1) (hm : A ≤ m) :
    B ^ 2 * (x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2) ≤ ((A - C + B) ^ 2 + B ^ 2) * (x1 ^ 2 + y1 ^ 2) := by
  have h4 : B ^ 2 * (x0 ^ 2 + y0 ^ 2) = (m - C) ^ 2 * (x1 ^ 2 + y1 ^ 2) := by
    have a1 : B * x0 = (m - C) * x1 := by linarith
    have a2 : B * y0 = (m - C) * y1 := by linarith
    have : B ^ 2 * (x0 ^ 2 + y0 ^ 2) = (B * x0) ^ 2 + (B * y0) ^ 2 := by ring
    rw [this, a1, a2]; ring
  rcases eq_or_lt_of_le (add_nonneg (sq_nonneg x1) (sq_nonneg y1)) with h0 | hpos
  · have hx1 : x1 = 0 := by nlinarith [sq_nonneg x1, sq_nonneg y1]
    have hy1 : y1 = 0 := by nlinarith [sq_nonneg x1, sq_nonneg y1]
    rw [← h0] at h4
    have : B ^ 2 * (x0 ^ 2 + y0 ^ 2) = 0 := by rw [h4]; ring
    subst hx1 hy1
    nlinarith
  · have hsum : m * (x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2) =
        A * (x0 ^ 2 + y0 ^ 2) + 2 * B * (x0 * x1 + y0 * y1) + C * (x1 ^ 2 + y1 ^ 2) := by
      linear_combination (-x0) * e0r - y0 * e0i - x1 * e1r - y1 * e1i
    have hcross : 2 * (x0 * x1 + y0 * y1) ≤ x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2 := by
      nlinarith [sq_nonneg (x0 - x1), sq_nonneg (y0 - y1)]
    have hN : 0 < x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2 := by nlinarith [sq_nonneg x0, sq_nonneg y0]
    have hmAB : m ≤ A + B := by
      by_contra hc
      push Not at hc
      have h1 : m * (x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2) ≤ (A + B) * (x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2) := by
        rw [hsum]
        have hB2 : 2 * B * (x0 * x1 + y0 * y1) ≤ B * (x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2) := by
          have := mul_le_mul_of_nonneg_left hcross hB; linarith
        have hC : C * (x1 ^ 2 + y1 ^ 2) ≤ A * (x1 ^ 2 + y1 ^ 2) :=
          mul_le_mul_of_nonneg_right (by linarith) hpos.le
        nlinarith
      nlinarith
    have hmc : (m - C) ^ 2 ≤ (A - C + B) ^ 2 := by
      have h1 : 0 ≤ m - C := by linarith
      have h2 : m - C ≤ A - C + B := by linarith
      nlinarith
    have : B ^ 2 * (x0 ^ 2 + y0 ^ 2 + x1 ^ 2 + y1 ^ 2) =
        (m - C) ^ 2 * (x1 ^ 2 + y1 ^ 2) + B ^ 2 * (x1 ^ 2 + y1 ^ 2) := by
      rw [← h4]; ring
    rw [this]
    nlinarith [mul_le_mul_of_nonneg_right hmc hpos.le]
noncomputable def Mx (A B C : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(A : ℂ), (B : ℂ); (B : ℂ), (C : ℂ)]
lemma eig2 (A B C : ℝ) (hB0 : 0 ≤ B) (hAC0 : 0 < A - C) (hApos : 0 < A)
    (φ : Fin 2 → ℂ) (m : ℝ) (hφ0 : φ ≠ 0) (heig : Mx A B C *ᵥ φ = (m : ℂ) • φ)
    (htop : ∀ x : Fin 2 → ℂ, (star x ⬝ᵥ (Mx A B C *ᵥ x)).re ≤ m * (star x ⬝ᵥ x).re) :
    0 < (φ 0).re ^ 2 + (φ 0).im ^ 2 + ((φ 1).re ^ 2 + (φ 1).im ^ 2) ∧
      B ^ 2 * ((φ 0).re ^ 2 + (φ 0).im ^ 2 + ((φ 1).re ^ 2 + (φ 1).im ^ 2)) ≤
        ((A - C + B) ^ 2 + B ^ 2) * ((φ 1).re ^ 2 + (φ 1).im ^ 2) := by
  have hmA : A ≤ m := by
    have := htop ![1, 0]
    simpa [Mx, mulVec, dotProduct, Fin.sum_univ_two] using this
  have r0 := congrFun heig 0
  have r1 := congrFun heig 1
  simp [Mx, mulVec, dotProduct, Fin.sum_univ_two] at r0 r1
  have e0r := congrArg Complex.re r0
  have e0i := congrArg Complex.im r0
  have e1r := congrArg Complex.re r1
  have e1i := congrArg Complex.im r1
  simp [Complex.mul_re, Complex.mul_im] at e0r e0i e1r e1i
  have key := eig_bound A B C m (φ 0).re (φ 0).im (φ 1).re (φ 1).im hB0 hAC0 e0r e0i e1r e1i hmA
  refine ⟨?_, by linarith [key]⟩
  rcases lt_or_eq_of_le (add_nonneg (add_nonneg (sq_nonneg (φ 0).re) (sq_nonneg (φ 0).im))
    (add_nonneg (sq_nonneg (φ 1).re) (sq_nonneg (φ 1).im))) with h | h
  · exact h
  · exfalso; apply hφ0
    have h0 : (φ 0).re = 0 ∧ (φ 0).im = 0 ∧ (φ 1).re = 0 ∧ (φ 1).im = 0 := by
      refine ⟨?_, ?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg (φ 0).re, sq_nonneg (φ 0).im,
        sq_nonneg (φ 1).re, sq_nonneg (φ 1).im]
    ext i; fin_cases i
    · exact Complex.ext h0.1 h0.2.1
    · exact Complex.ext h0.2.2.1 h0.2.2.2
lemma final2 (Δ e a0 a1 : ℝ) (hΔ : 0 < Δ) (he : 0 ≤ e) (heΔ : e ≤ Δ) (ha0 : 0 ≤ a0) (ha1 : 0 ≤ a1)
    (hN : 0 < a0 + a1) (key : e ^ 2 * (a0 + a1) ≤ ((Δ + e) ^ 2 + e ^ 2) * a1) :
    e ^ 2 / (5 * Δ ^ 2) ≤ 1 - a0 / (a0 + a1) := by
  have hK : (Δ + e) ^ 2 + e ^ 2 ≤ 5 * Δ ^ 2 := by nlinarith
  have h1 : e ^ 2 * (a0 + a1) ≤ 5 * Δ ^ 2 * a1 := key.trans (mul_le_mul_of_nonneg_right hK ha1)
  rw [show 1 - a0 / (a0 + a1) = a1 / (a0 + a1) by field_simp; ring]
  rw [div_le_div_iff₀ (by positivity) hN]
  linarith
theorem davis_kahan_noise_sharpness (lam Δ e : ℝ) (hΔ : 0 < Δ) (hΔl : Δ ≤ lam) (he : 0 ≤ e)
    (heΔ : e ≤ Δ) :
    ∃ (ψ : Fin 2 → ℂ) (ν ξ : Matrix (Fin 2) (Fin 2) ℂ),
      star ψ ⬝ᵥ ψ = 1 ∧ ν.PosSemidef ∧ star ψ ⬝ᵥ (ν *ᵥ ψ) = 0 ∧ Δ ≤ lam - ‖ν‖ ∧
      ξ.IsHermitian ∧ ‖ξ‖ ≤ e ∧
      ∀ (φ : Fin 2 → ℂ) (m : ℝ), φ ≠ 0 →
        ((lam : ℂ) • vecMulVec ψ (star ψ) + ν + ξ) *ᵥ φ = (m : ℂ) • φ →
        (∀ x : Fin 2 → ℂ, (star x ⬝ᵥ (((lam : ℂ) • vecMulVec ψ (star ψ) + ν + ξ) *ᵥ x)).re ≤
          m * (star x ⬝ᵥ x).re) →
        e ^ 2 / (5 * Δ ^ 2) ≤ 1 - Complex.normSq (star φ ⬝ᵥ ψ) / (star φ ⬝ᵥ φ).re := by
  set ψ : Fin 2 → ℂ := ![1, 0] with hψ
  set ν : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, ((lam - Δ : ℝ) : ℂ)] with hν
  set ξ : Matrix (Fin 2) (Fin 2) ℂ := !![0, (e : ℂ); (e : ℂ), 0] with hξ
  have hv : vecMulVec ψ (star ψ) = !![1, 0; 0, 0] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hψ, vecMulVec]
  have hσ : (lam : ℂ) • vecMulVec ψ (star ψ) + ν + ξ = Mx lam e (lam - Δ) := by
    rw [hv]
    ext i j; fin_cases i <;> fin_cases j <;> simp [hν, hξ, Mx]
  have hψn : star ψ ⬝ᵥ ψ = 1 := by simp [hψ, dotProduct, Fin.sum_univ_two]
  have hνpsd : ν.PosSemidef := by
    have : ν = Matrix.diagonal ![0, ((lam - Δ : ℝ) : ℂ)] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [hν]
    rw [this]; apply PosSemidef.diagonal
    intro i; fin_cases i
    · simp
    · exact Complex.zero_le_real.mpr (by simp; linarith)
  have hνψ : star ψ ⬝ᵥ (ν *ᵥ ψ) = 0 := by simp [hψ, hν, dotProduct, mulVec, Fin.sum_univ_two]
  have hνn : ‖ν‖ ≤ lam - Δ := by
    apply QuantumOnePCA369.PauliPCA.hermitian_opnorm_le_of_rayleigh ν hνpsd.isHermitian
    intro x
    have h1 : (star x ⬝ᵥ (ν *ᵥ x)).re = (lam - Δ) * Complex.normSq (x 1) := by
      simp [hν, dotProduct, mulVec, Fin.sum_univ_two, Complex.mul_re, Complex.normSq_apply]; ring
    have h2 : (star x ⬝ᵥ x).re = Complex.normSq (x 0) + Complex.normSq (x 1) := by
      simp [dotProduct, Fin.sum_univ_two, Complex.normSq_apply]
    rw [h1, h2, abs_of_nonneg (mul_nonneg (by linarith) (Complex.normSq_nonneg _))]
    have := Complex.normSq_nonneg (x 0)
    nlinarith
  have hξh : ξ.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [hξ]
  have hξn : ‖ξ‖ ≤ e := by
    apply QuantumOnePCA369.PauliPCA.hermitian_opnorm_le_of_rayleigh ξ hξh
    intro x
    have h1 : (star x ⬝ᵥ (ξ *ᵥ x)).re = e * (2 * ((x 0).re * (x 1).re + (x 0).im * (x 1).im)) := by
      simp [hξ, dotProduct, mulVec, Fin.sum_univ_two, Complex.mul_re]; ring
    have h2 : (star x ⬝ᵥ x).re = (x 0).re ^ 2 + (x 0).im ^ 2 + ((x 1).re ^ 2 + (x 1).im ^ 2) := by
      simp [dotProduct, Fin.sum_univ_two, Complex.mul_re]; ring
    rw [h1, h2, abs_le]
    constructor
    · nlinarith [sq_nonneg ((x 0).re + (x 1).re), sq_nonneg ((x 0).im + (x 1).im),
        mul_nonneg he (add_nonneg (sq_nonneg ((x 0).re + (x 1).re)) (sq_nonneg ((x 0).im + (x 1).im)))]
    · nlinarith [sq_nonneg ((x 0).re - (x 1).re), sq_nonneg ((x 0).im - (x 1).im),
        mul_nonneg he (add_nonneg (sq_nonneg ((x 0).re - (x 1).re)) (sq_nonneg ((x 0).im - (x 1).im)))]
  refine ⟨ψ, ν, ξ, hψn, hνpsd, hνψ, by linarith, hξh, hξn, ?_⟩
  intro φ m hφ0 heig htop
  rw [hσ] at heig htop
  have hAC : (0 : ℝ) < lam - (lam - Δ) := by linarith
  obtain ⟨hN, key⟩ := eig2 lam e (lam - Δ) he hAC (by linarith) φ m hφ0 heig htop
  have hfid : Complex.normSq (star φ ⬝ᵥ ψ) = (φ 0).re ^ 2 + (φ 0).im ^ 2 := by
    simp [hψ, dotProduct, Fin.sum_univ_two, Complex.normSq_apply]; ring
  have hNe : (star φ ⬝ᵥ φ).re = (φ 0).re ^ 2 + (φ 0).im ^ 2 + ((φ 1).re ^ 2 + (φ 1).im ^ 2) := by
    simp [dotProduct, Fin.sum_univ_two, Complex.mul_re]; ring
  rw [hfid, hNe]
  have e2 : lam - (lam - Δ) = Δ := by ring
  rw [e2] at key
  exact final2 Δ e _ _ hΔ he heΔ (by positivity) (by positivity) hN key
end QuantumOnePCA369.PauliPCA.DKNaux
open Matrix in
open scoped Matrix.Norms.L2Operator ComplexOrder in
theorem solution :
    ∀ (lam Δ e : ℝ), 0 < Δ → Δ ≤ lam → 0 ≤ e → e ≤ Δ → ∃ (ψ : Fin 2 → ℂ) (ν ξ : Matrix (Fin 2) (Fin 2) ℂ), star ψ ⬝ᵥ ψ = 1 ∧ ν.PosSemidef ∧ star ψ ⬝ᵥ (ν *ᵥ ψ) = 0 ∧ Δ ≤ lam - ‖ν‖ ∧ ξ.IsHermitian ∧ ‖ξ‖ ≤ e ∧ ∀ (φ : Fin 2 → ℂ) (m : ℝ), φ ≠ 0 → ((lam : ℂ) • vecMulVec ψ (star ψ) + ν + ξ) *ᵥ φ = (m : ℂ) • φ → (∀ x : Fin 2 → ℂ, (star x ⬝ᵥ (((lam : ℂ) • vecMulVec ψ (star ψ) + ν + ξ) *ᵥ x)).re ≤ m * (star x ⬝ᵥ x).re) → e ^ 2 / (5 * Δ ^ 2) ≤ 1 - Complex.normSq (star φ ⬝ᵥ ψ) / (star φ ⬝ᵥ φ).re := by
  intro lam Δ e h1 h2 h3 h4
  exact QuantumOnePCA369.PauliPCA.DKNaux.davis_kahan_noise_sharpness lam Δ e h1 h2 h3 h4
