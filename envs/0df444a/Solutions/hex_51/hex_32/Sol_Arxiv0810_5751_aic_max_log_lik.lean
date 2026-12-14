-- Prove2me | solution 1 for Arxiv0810_5751.aic_max_log_lik
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T13:13:19.714034+00:00
-- url     : https://prove2.me/submissions/8b5cf91d-5082-45fc-aab5-2e9805930da8

import Mathlib
import Definitions.hex_5b.hex_78.Def_Arxiv0810_5751_Basic

open MeasureTheory Matrix Arxiv0810_5751
open scoped ComplexOrder

private lemma whiteLogLik_formula {K M P : ℕ} (y : Fin M → ℂ)
    (s : Fin K → (Fin P → ℂ) → Fin M → ℂ) (θ : Fin P → ℂ)
    {t : ℝ} (ht : 0 < t) :
    whiteLogLik t y s θ =
      -(M : ℝ) * Real.log Real.pi - M * Real.log t - residSq y s θ / t := by
  have hinv : ((t : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ))⁻¹ =
      (t : ℂ)⁻¹ • (1 : Matrix (Fin M) (Fin M) ℂ) := by
    apply Matrix.inv_eq_left_inv
    rw [Matrix.smul_mul, one_mul, smul_smul,
      inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr ht.ne'), one_smul]
  have hdot : star (residual y s θ) ⬝ᵥ residual y s θ = (residSq y s θ : ℂ) := by
    unfold dotProduct residSq
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.star_apply, Complex.star_def, mul_comm, Complex.mul_conj]
  have hp : Real.pi ^ M ≠ 0 := pow_ne_zero _ Real.pi_pos.ne'
  have htM : t ^ M ≠ 0 := pow_ne_zero _ ht.ne'
  rw [whiteLogLik, likelihood, Matrix.det_smul, Matrix.det_one, Fintype.card_fin,
    mul_one, ← Complex.ofReal_pow, Complex.ofReal_re, hinv, Matrix.smul_mulVec,
    Matrix.one_mulVec, dotProduct_smul, hdot, smul_eq_mul, ← Complex.ofReal_inv,
    ← Complex.ofReal_mul, Complex.ofReal_re,
    Real.log_mul (inv_ne_zero (mul_ne_zero hp htM)) (Real.exp_pos _).ne',
    Real.log_inv, Real.log_mul hp htM, Real.log_pow, Real.log_pow, Real.log_exp,
    div_eq_mul_inv]
  ring

theorem solution {K M P : ℕ} (y : Fin M → ℂ) (s : Fin K → (Fin P → ℂ) → Fin M → ℂ)
    (θhat : Fin P → ℂ) (hmin : ∀ θ : Fin P → ℂ, residSq y s θhat ≤ residSq y s θ)
    (hr : residual y s θhat ≠ 0) :
    IsGreatest {L : ℝ | ∃ (θ : Fin P → ℂ) (σ2 : ℝ), 0 < σ2 ∧ whiteLogLik σ2 y s θ = L}
        (concLogLik y s θhat) ∧
    aic y s θhat =
      -2 * sSup {L : ℝ | ∃ (θ : Fin P → ℂ) (σ2 : ℝ), 0 < σ2 ∧ whiteLogLik σ2 y s θ = L} +
        2 * (2 * P) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hr
  have hM : 0 < (M : ℝ) := by exact_mod_cast (Nat.zero_le i.val).trans_lt i.isLt
  have hR : 0 < residSq y s θhat := by
    exact Finset.sum_pos' (fun j _ => Complex.normSq_nonneg (residual y s θhat j))
      ⟨i, Finset.mem_univ i, Complex.normSq_pos.mpr hi⟩
  let v := residSq y s θhat / (M : ℝ)
  have hv : 0 < v := div_pos hR hM
  have hMv : (M : ℝ) * v = residSq y s θhat := by
    rw [mul_comm]
    exact div_mul_cancel₀ _ hM.ne'
  have hmax : IsGreatest
      {L : ℝ | ∃ (θ : Fin P → ℂ) (σ2 : ℝ), 0 < σ2 ∧ whiteLogLik σ2 y s θ = L}
      (concLogLik y s θhat) := by
    refine ⟨⟨θhat, v, hv, ?_⟩, ?_⟩
    · have hratio : residSq y s θhat / v = (M : ℝ) := (div_eq_iff hv.ne').mpr hMv.symm
      rw [whiteLogLik_formula y s θhat hv, hratio, concLogLik, sub_right_comm]
    · rintro _ ⟨θ, t, ht, rfl⟩
      rw [whiteLogLik_formula y s θ ht, concLogLik]
      have hlog := Real.log_le_sub_one_of_pos (div_pos hv ht)
      rw [Real.log_div hv.ne' ht.ne'] at hlog
      have hbound := mul_le_mul_of_nonneg_left hlog hM.le
      rw [mul_sub (M : ℝ) (v / t), ← mul_div_assoc, hMv, mul_one] at hbound
      linarith only [hbound, div_le_div_of_nonneg_right (hmin θ) ht.le]
  exact ⟨hmax, by rw [hmax.csSup_eq]; rfl⟩
