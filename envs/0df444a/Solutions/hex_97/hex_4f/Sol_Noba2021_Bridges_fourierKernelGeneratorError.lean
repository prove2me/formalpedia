-- Prove2me | solution 1 for Noba2021.Bridges.fourierKernelGeneratorError
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T16:34:53.479314+00:00
-- url     : https://prove2.me/submissions/876ee675-cc13-4f43-84c4-e1ce8c183e0a

import Theorems.hex_56.hex_03.Thm_Noba2021_Bridges_characteristicSecondOrderBound
import Mathlib
open MeasureTheory Set Filter
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (K Ψ : ℝ → ℂ)
    (hK : Measurable K) (hΨ : Measurable Ψ) (hR : ∀ u, (Ψ u).re ≤ 0)
    (h2 : Integrable (fun u => ‖K u‖*‖Ψ u‖^2) μ) (t : ℝ) (ht : 0 < t) (x : ℝ) :
    ‖∫ u, K u*Complex.exp (Complex.I*(↑(x*u):ℂ))*
        ((Complex.exp ((t:ℂ)*Ψ u)-1)/(t:ℂ)-Ψ u) ∂μ‖ ≤
      3*t*(∫ u, ‖K u‖*‖Ψ u‖^2 ∂μ) := by
  let F (u : ℝ) := K u*Complex.exp (Complex.I*(↑(x*u):ℂ))*
      ((Complex.exp ((t:ℂ)*Ψ u)-1)/(t:ℂ)-Ψ u)
  have hf : Measurable F := by unfold F; fun_prop
  have H (u : ℝ) : ‖F u‖ ≤ (3*t)*(‖K u‖*‖Ψ u‖^2) := by
    have hRe : ((t:ℂ)*Ψ u).re ≤ 0 := by
      simpa only [Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero] using mul_nonpos_of_nonneg_of_nonpos ht.le (hR u)
    have h := Noba2021.Bridges.characteristicSecondOrderBound ((t:ℂ)*Ψ u) hRe
    have he : (Complex.exp ((t:ℂ)*Ψ u)-1)/(t:ℂ)-Ψ u =
        (Complex.exp ((t:ℂ)*Ψ u)-1-(t:ℂ)*Ψ u)/(t:ℂ) := by
      have ht' : (t:ℂ) ≠ 0 := by exact_mod_cast ht.ne'
      field_simp [ht'] <;> ring
    have hI : ‖Complex.exp (Complex.I*(↑(x*u):ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      simp
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht,mul_pow] at h
    change ‖K u*Complex.exp (Complex.I*(↑(x*u):ℂ))*
      ((Complex.exp ((t:ℂ)*Ψ u)-1)/(t:ℂ)-Ψ u)‖ ≤ _
    rw [he,norm_mul,norm_mul,hI,mul_one,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ht]
    have h' : ‖Complex.exp ((t:ℂ)*Ψ u)-1-(t:ℂ)*Ψ u‖ / t ≤ 3*t*‖Ψ u‖^2 := by
      apply (div_le_iff₀ ht).mpr
      exact h.trans_eq (by ring)
    exact (mul_le_mul_of_nonneg_left h' (norm_nonneg _)).trans_eq (by ring)
  change ‖∫ u, F u ∂μ‖ ≤ _
  rw [← integral_const_mul]
  exact norm_integral_le_of_norm_le ((h2.const_mul (3*t)))
    (Eventually.of_forall H)
