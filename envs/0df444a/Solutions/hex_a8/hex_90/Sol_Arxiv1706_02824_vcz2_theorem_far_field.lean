-- Prove2me | solution 1 for Arxiv1706_02824.vcz2_theorem_far_field
-- status  : ACCEPTED   (prove)
-- author  : @fl-39
-- created : 2026-12-02T16:32:34.361392+00:00
-- url     : https://prove2.me/submissions/a94fac1c-b731-4a07-b58a-d4c7a3e60eb6

import Mathlib
import Definitions.hex_d6.hex_df.Def_Arxiv1706_02824_Basic
import Theorems.hex_e8.hex_35.Thm_Arxiv1706_02824_eq6_intensity_autocovariance
import Theorems.hex_0c.hex_1e.Thm_Arxiv1706_02824_eq8_temporal_incoherent_limit

open MeasureTheory ProbabilityTheory Filter Topology Real
open scoped ComplexConjugate

open Arxiv1706_02824

theorem solution {Omega : Type*} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (U : ℝ × ℝ → Omega → ℂ) (hU : IsCircularGaussian P U)
    (hmeas : ∀ x : ℝ, Measurable (fun p : ℝ × Omega => U (x, p.1) p.2))
    (W : ℝ → ℝ → ℝ → ℂ) (hW : IsCrossSpectralDensity P U W)
    (c R : ℝ) (hc : 0 < c) (hR : 0 < R)
    (S0 : ℝ → ℝ → ℝ) (g0 : ℝ → ℝ → ℂ) (hS0 : ∀ x ν, 0 ≤ S0 x ν) (hg0 : ∀ ν, g0 0 ν = 1)
    (hfar : ∀ x1 x2 ν : ℝ, 0 < ν → W x1 x2 ν = farFieldCSD c R S0 g0 x1 x2 ν)
    (hfreq : ∀ x1 x2 ν : ℝ, ν ≤ 0 → W x1 x2 ν = 0)
    (x1 x2 : ℝ) (hW2 : MemLp (W x1 x2) 2) :
    Tendsto (fun T : ℝ => T * intensityAutocov P U T x1 x2) atTop
      (𝓝 (∫ ν in Set.Ioi (0 : ℝ),
        ‖ft (fun y => (S0 y ν : ℂ)) ((x1 - x2) / (wavelength c ν * R))‖ ^ 2 *
          ‖ft (fun y => g0 y ν) ((x1 + x2) / (2 * wavelength c ν * R))‖ ^ 2 /
            (wavelength c ν ^ 2 * R ^ 2))) := by
  have _ := hS0
  have _ := hg0
  have hlimC := (eq8_temporal_incoherent_limit (W x1 x2) (hW x1 x2).1 hW2).1
  have hlimR : Tendsto (fun T : ℝ => ((T : ℂ) * sincSqIntegral (W x1 x2) T).re) atTop
      (𝓝 (∫ ν : ℝ, ‖W x1 x2 ν‖ ^ 2)) := by
    have h := (Complex.continuous_re.tendsto _).comp hlimC
    simpa [Function.comp_def] using h
  have hint_eq : (∫ ν : ℝ, ‖W x1 x2 ν‖ ^ 2) =
      ∫ ν in Set.Ioi (0 : ℝ),
        ‖ft (fun y => (S0 y ν : ℂ)) ((x1 - x2) / (wavelength c ν * R))‖ ^ 2 *
          ‖ft (fun y => g0 y ν) ((x1 + x2) / (2 * wavelength c ν * R))‖ ^ 2 /
            (wavelength c ν ^ 2 * R ^ 2) := by
    have hrestrict : (∫ ν : ℝ, ‖W x1 x2 ν‖ ^ 2) = ∫ ν in Set.Ioi (0 : ℝ), ‖W x1 x2 ν‖ ^ 2 := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun ν hν => ?_).symm
      have hle : ν ≤ 0 := by simpa [Set.mem_Ioi] using hν
      simp [hfreq x1 x2 ν hle]
    rw [hrestrict]
    refine setIntegral_congr_fun measurableSet_Ioi fun ν hν => ?_
    have hνpos : 0 < ν := hν
    rw [hfar x1 x2 ν hνpos]
    unfold farFieldCSD
    rw [norm_mul, norm_mul, norm_div]
    have hexp : ‖Complex.exp (Complex.I * ((π * (x1 ^ 2 - x2 ^ 2) / (wavelength c ν * R) : ℝ) : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hlamR : 0 < wavelength c ν * R := mul_pos (div_pos hc hνpos) hR
    rw [hexp, Complex.norm_real, Real.norm_of_nonneg hlamR.le, mul_pow, mul_pow, div_pow, one_pow, mul_pow]
    ring
  rw [hint_eq] at hlimR
  refine hlimR.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with T hT
  have h6 := (eq6_intensity_autocovariance P U hU hmeas W hW T hT x1 x2).2.2
  rw [← h6, ← Complex.ofReal_mul, Complex.ofReal_re]
