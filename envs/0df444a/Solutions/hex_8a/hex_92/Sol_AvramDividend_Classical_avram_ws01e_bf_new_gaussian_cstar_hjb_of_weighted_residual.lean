-- Prove2me | solution 1 for AvramDividend.Classical.avram_ws01e_bf_new_gaussian_cstar_hjb_of_weighted_residual
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-10-29T01:07:15.286078+00:00
-- url     : https://prove2.me/submissions/dd2be253-37e7-418e-a21b-0ed65853e79b

import Mathlib
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_e6.hex_61.Def_AvramDividend_Classical_ScaleFunction
import Theorems.hex_4c.hex_4d.Thm_AvramDividend_Classical_scaleFunction_contDiff_two_of_gaussian
import Theorems.hex_c1.hex_39.Thm_AvramDividend_Classical_gaussian_psi_superlinear_of_positive_sigma
import Theorems.hex_09.hex_7a.Thm_AvramDividend_Classical_scaleFunction_origin_zero_of_superlinear_psi_nonnegative_q
import Theorems.hex_1f.hex_e8.Thm_AvramDividend_Classical_generator_residual_continuousOn_Ioi_of_zero_origin_C2
import Theorems.hex_8d.hex_72.Thm_AvramDividend_Classical_scaleFunction_tilted_positive_monotone
import Theorems.hex_19.hex_ca.Thm_AvramDividend_Classical_scaleDeriv_nonzero_at_finite_cstar_of_tilted_monotone
import Theorems.hex_21.hex_a2.Thm_AvramDividend_Classical_scaleFunction_generator_q_harmonic_of_nonzero_factor_gaussian
import Theorems.hex_dd.hex_e2.Thm_AvramDividend_Classical_avram_ws01e_bf_new_gaussian_cstar_hjb_of_interior_scale
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open AvramDividend.Classical MeasureTheory Set Topology
open scoped NNReal ENNReal
/-- Gaussian cap HJB follows from the genuine weighted residual identity family. -/
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (q : ℝ) (hq : 0 < q)
    (W : ℝ → ℝ) (hW : IsScaleFunction X q W)
    (hσ : 0 < X.σ) (ha : 0 < (cstar W).toReal)
    (hweighted : ∀ θ : ℝ, 0 ≤ θ → q < X.ψ θ →
      IntegrableOn (fun x : ℝ => Real.exp (-(θ * x)) *
        (X.generator W x - q * W x)) (Ioi (0 : ℝ)) ∧
      (∫ x in Ioi (0 : ℝ), Real.exp (-(θ * x)) *
        (X.generator W x - q * W x)) = 0) :
    X.GeneratorIntegrable (vcstar W) (cstar W).toReal ∧
      X.generator (vcstar W) (cstar W).toReal -
        q * vcstar W (cstar W).toReal = 0 ∧
      max (X.generator (vcstar W) (cstar W).toReal -
          q * vcstar W (cstar W).toReal)
          (1 - deriv (vcstar W) (cstar W).toReal) = 0 := by
  have hC2 : ContDiffOn ℝ 2 W (Ioi (0 : ℝ)) :=
    scaleFunction_contDiff_two_of_gaussian X hX q hq W hW hσ
  have hzero : W 0 = 0 :=
    scaleFunction_origin_zero_of_superlinear_psi_nonnegative_q
      X q (le_of_lt hq) W hW
      (gaussian_psi_superlinear_of_positive_sigma X hσ)
  have hcont : ContinuousOn
      (fun x : ℝ => X.generator W x - q * W x) (Ioi 0) :=
    generator_residual_continuousOn_Ioi_of_zero_origin_C2
      X q W hW hzero hC2
  obtain ⟨hWpos, φ, hφ, hmono⟩ :=
    scaleFunction_tilted_positive_monotone X hX q hq W hW
  have hWdiff : ∀ y : ℝ, 0 < y → DifferentiableAt ℝ W y := by
    intro y hy
    exact (hC2.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioi.mem_nhds hy)
  have hk : divE (1 : ℝ) (scaleDeriv W (cstar W).toReal) ≠ 0 :=
    scaleDeriv_nonzero_at_finite_cstar_of_tilted_monotone
      X hX q hq W hW ha hWpos hWdiff ⟨φ, hφ, hmono⟩
  have hc : (0 : ENNReal) < cstar W :=
    (ENNReal.toReal_pos_iff.1 ha).1
  have hinside := scaleFunction_generator_q_harmonic_of_nonzero_factor_gaussian
    X hX q hq W hW hσ hc hC2 hk hcont hweighted
  exact avram_ws01e_bf_new_gaussian_cstar_hjb_of_interior_scale
    X hX q hq W hW hσ ha (fun x hx => (hinside x hx).2)
