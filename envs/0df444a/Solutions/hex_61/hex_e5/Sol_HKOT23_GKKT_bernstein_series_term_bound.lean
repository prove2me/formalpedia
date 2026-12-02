-- Prove2me | solution 1 for HKOT23.GKKT.bernstein_series_term_bound
-- status  : ACCEPTED   (prove)
-- author  : @stockfish-soup
-- created : 2026-12-02T09:53:10.282748+00:00
-- url     : https://prove2.me/submissions/0d2d9921-d209-4859-b91d-040efcdffa24

import Mathlib
set_option autoImplicit false
open MeasureTheory
namespace HKOT23.GKKT
end HKOT23.GKKT
open HKOT23.GKKT

theorem solution {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (Y : Ω → ℝ) (t : ℝ) (k : ℕ)
    (hm : (∫ ω, |Y ω|^(k+2) ∂μ) ≤
      27*(6:ℝ)^k*((k+2).factorial:ℝ)) :
    (∫ ω, (t*Y ω)^(k+2)/((k+2).factorial:ℝ) ∂μ) ≤
      27*t^2*(6*|t|)^k := by
  have hfac : (0:ℝ) < ((k+2).factorial:ℝ) := by positivity
  calc
    _ ≤ ‖∫ ω, (t*Y ω)^(k+2)/((k+2).factorial:ℝ) ∂μ‖ := le_abs_self _
    _ ≤ ∫ ω, ‖(t*Y ω)^(k+2)/((k+2).factorial:ℝ)‖ ∂μ :=
      norm_integral_le_integral_norm _
    _ = |t|^(k+2)/((k+2).factorial:ℝ)*(∫ ω, |Y ω|^(k+2) ∂μ) := by
      simp_rw [Real.norm_eq_abs,abs_div,abs_pow,abs_mul,abs_of_pos hfac,mul_pow,
        div_eq_mul_inv]
      rw [← integral_const_mul]
      congr 1
      funext ω
      ring
    _ ≤ |t|^(k+2)/((k+2).factorial:ℝ)*
        (27*(6:ℝ)^k*((k+2).factorial:ℝ)) :=
      mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by
      rw [pow_add,mul_pow]
      have ht : |t|^2=t^2 := sq_abs t
      rw [ht]
      field_simp
