-- Prove2me | solution 2 for GRH.primitive_nonprincipal_corrected_prime_ramp_upper_windows_at_or_below_verified_line
-- status  : ACCEPTED   (prove)
-- author  : @journeyseeker29
-- created : 2026-11-27T21:26:41.713733+00:00
-- url     : https://prove2.me/submissions/55481f20-3042-4df7-868a-87860243940e

import Mathlib
import Theorems.hex_3a.hex_8f.Thm_TowardsGRH_LW56e2_b83dbbd_dirichlet_zero_free_bound
import Theorems.hex_04.hex_69.Thm_GRH_primitive_nonprincipal_LFunction_nonzero_below_record
import Theorems.hex_d7.hex_9e.Thm_GRH_nonprincipal_corrected_prime_ramp_mellin_inversion_of_zero_free

open Finset ArithmeticFunction Set

theorem solution :
    ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), χ.IsPrimitive → χ ≠ 1 →
      ∀ θ : ℝ, 1/2 < θ → θ ≤ (0.8749570698:ℝ) → ∃ δ C : ℝ, 0 < δ ∧ 0 ≤ C ∧
        ∀ X : ℝ, 1 ≤ X → ∃ Y : ℝ, X ≤ Y ∧ ∀ y ∈ Icc Y (Y^(1+δ)),
          (∑ n ∈ range (⌊y⌋₊+1), vonMangoldt n * (χ (n:ZMod q)).re * max (y/(n:ℝ)-1) 0) +
              y * (deriv χ.LFunction 1 / χ.LFunction 1).re ≤ C*y^θ := by
  intro q _ χ hprim hχ θ hθ1 hθ2
  have hzf : ∀ z : ℂ, (1/2 + θ)/2 < z.re → χ.LFunction z ≠ 0 := by
    intro z hz
    by_cases hr : z.re ≤ (0.8749570698:ℝ)
    · exact GRH.primitive_nonprincipal_LFunction_nonzero_below_record q χ hprim hχ z
        (by linarith) hr
    · exact TowardsGRH_LW56e2_b83dbbd.dirichlet_zero_free_bound χ (lt_of_not_ge hr)
        (fun h => hχ h.1)
  have hθlt1 : θ < 1 := by norm_num at hθ2 ⊢; linarith
  have hM := GRH.nonprincipal_corrected_prime_ramp_mellin_inversion_of_zero_free χ hχ
    ((1/2+θ)/2) θ (by linarith) (by linarith) hθlt1 hzf
  simp only at hM
  obtain ⟨hint, hformula⟩ := hM
  set F : ℝ → ℂ := fun t => -logDeriv χ.LFunction ((θ:ℂ) + (t:ℂ) * Complex.I) /
    (((θ:ℂ) + (t:ℂ) * Complex.I) * (((θ:ℂ) + (t:ℂ) * Complex.I) - 1)) with hF
  refine ⟨1, (1 / (2 * Real.pi)) * ∫ t, ‖F t‖, one_pos, by positivity, ?_⟩
  intro X hX
  refine ⟨X + 1, by linarith, ?_⟩
  intro y hy
  have hy1 : 1 < y := by linarith [hy.1]
  have hy0 : 0 < y := by linarith
  have key := hformula y hy1
  have hre : (∑ n ∈ range (⌊y⌋₊+1), vonMangoldt n * (χ (n:ZMod q)).re * max (y/(n:ℝ)-1) 0) +
      y * (deriv χ.LFunction 1 / χ.LFunction 1).re =
      ((∑ n ∈ range (⌊y⌋₊ + 1), (vonMangoldt n : ℂ) * χ (n : ZMod q) *
        (max (y / (n : ℝ) - 1) 0 : ℝ)) + (y : ℂ) * (deriv χ.LFunction 1 / χ.LFunction 1)).re := by
    simp [Complex.re_sum, Complex.mul_re]
  rw [hre, key]
  refine (Complex.re_le_norm _).trans ?_
  rw [norm_mul]
  have h2pi : ‖(1 / (2 * (Real.pi : ℂ)))‖ = 1 / (2 * Real.pi) := by
    rw [norm_div, norm_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos]
    norm_num
  rw [h2pi, mul_assoc]
  gcongr
  calc ‖∫ t : ℝ, (y : ℂ) ^ ((θ:ℂ) + (t:ℂ) * Complex.I) * F t‖
      ≤ ∫ t : ℝ, ‖(y : ℂ) ^ ((θ:ℂ) + (t:ℂ) * Complex.I) * F t‖ := MeasureTheory.norm_integral_le_integral_norm _
    _ = ∫ t : ℝ, y ^ θ * ‖F t‖ := by
        congr 1; ext t
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos hy0]
        simp
    _ = (∫ t : ℝ, ‖F t‖) * y ^ θ := by rw [MeasureTheory.integral_const_mul, mul_comm]
