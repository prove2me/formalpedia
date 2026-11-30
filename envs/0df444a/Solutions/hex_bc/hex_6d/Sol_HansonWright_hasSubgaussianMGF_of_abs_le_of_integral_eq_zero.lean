-- Prove2me | solution 1 for HansonWright.hasSubgaussianMGF_of_abs_le_of_integral_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:59:15.044471+00:00
-- url     : https://prove2.me/submissions/377f106a-114b-4cf7-83d0-c29240315770

import Definitions.hex_fc.hex_00.Def_SLT_SubGaussian
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.InnerProductSpace.SingularValues
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.MeasureTheory.Function.SpecialFunctions.Inner
import Definitions.hex_20.hex_0e.Def_SLT_HansonWright
import Theorems.hex_87.hex_4e.Thm_HansonWright_randomVector_apply
import Theorems.hex_64.hex_79.Thm_HansonWright_coordinateMask_apply
import Theorems.hex_a1.hex_cb.Thm_HansonWright_subtypeMask_apply
import Theorems.hex_78.hex_a9.Thm_HansonWright_exp_le_chord
import Theorems.hex_c9.hex_85.Thm_IsSubGaussianProcess_symm

attribute [local simp] HansonWright.randomVector_apply
attribute [local simp] HansonWright.coordinateMask_apply
attribute [local simp] HansonWright.subtypeMask_apply

set_option autoImplicit false
open MeasureTheory ProbabilityTheory Real
open scoped BigOperators NNReal
noncomputable section
open HansonWright
variable {Ω : Type*} [MeasurableSpace Ω]
namespace HansonWright
theorem _root_.solution {μ : Measure Ω}
    [IsProbabilityMeasure μ] {Y : Ω → ℝ} {R : ℝ}
    (hY_meas : AEMeasurable Y μ) (hR : 0 ≤ R)
    (hY_bound : ∀ᵐ ω ∂μ, |Y ω| ≤ R) (hY_center : ∫ ω, Y ω ∂μ = 0) :
    HasSubgaussianMGF Y ⟨R ^ 2, sq_nonneg R⟩ μ := by
  have hY_range : ∀ᵐ ω ∂μ, Y ω ∈ Set.Icc (-R) R := by
    filter_upwards [hY_bound] with ω hω
    exact abs_le.mp hω
  have hY_int : Integrable Y μ := Integrable.of_mem_Icc (-R) R hY_meas hY_range
  refine ⟨?_, ?_⟩
  · intro t
    exact integrable_exp_mul_of_mem_Icc hY_meas hY_range
  · intro t
    by_cases hR0 : R = 0
    · have hY_zero : Y =ᵐ[μ] 0 := by
        filter_upwards [hY_bound] with ω hω
        rw [hR0] at hω
        exact abs_eq_zero.mp (le_antisymm hω (abs_nonneg _))
      have hmgf : mgf Y μ t = 1 := by
        unfold mgf
        calc ∫ ω, exp (t * Y ω) ∂μ
            = ∫ _ω, (1 : ℝ) ∂μ := by
                apply integral_congr_ae
                filter_upwards [hY_zero] with ω hω
                simp [hω]
          _ = 1 := by simp
      change mgf Y μ t ≤ exp (R ^ 2 * t ^ 2 / 2)
      rw [hmgf, hR0]
      simp
    · have hR_pos : 0 < R := lt_of_le_of_ne hR (Ne.symm hR0)
      let chord : Ω → ℝ := fun ω =>
        ((R - Y ω) / (2 * R)) * exp (t * (-R)) +
          ((Y ω + R) / (2 * R)) * exp (t * R)
      have hchord_int : Integrable chord μ := by
        dsimp [chord]
        exact ((((integrable_const R).sub hY_int).div_const (2 * R)).mul_const _).add
          (((hY_int.add (integrable_const R)).div_const (2 * R)).mul_const _)
      have hpoint : (fun ω => exp (t * Y ω)) ≤ᵐ[μ] chord := by
        filter_upwards [hY_range] with ω hω
        exact exp_le_chord hR_pos hω
      have hmono : mgf Y μ t ≤ ∫ ω, chord ω ∂μ := by
        unfold mgf
        exact integral_mono_ae (integrable_exp_mul_of_mem_Icc hY_meas hY_range)
          hchord_int hpoint
      have hleft_int :
          Integrable (fun ω => (R - Y ω) / (2 * R) * exp (t * (-R))) μ :=
        (((integrable_const R).sub hY_int).div_const (2 * R)).mul_const _
      have hright_int :
          Integrable (fun ω => (Y ω + R) / (2 * R) * exp (t * R)) μ :=
        ((hY_int.add (integrable_const R)).div_const (2 * R)).mul_const _
      have hchord_eq : ∫ ω, chord ω ∂μ = cosh (t * R) := by
        dsimp [chord]
        rw [integral_add hleft_int hright_int]
        rw [integral_mul_const, integral_mul_const]
        rw [integral_div, integral_div]
        rw [integral_sub (integrable_const R) hY_int,
          integral_add hY_int (integrable_const R)]
        simp [hY_center, Real.cosh_eq, mul_comm]
        field_simp [hR_pos.ne']
        ring
      calc mgf Y μ t
          ≤ ∫ ω, chord ω ∂μ := hmono
        _ = cosh (t * R) := hchord_eq
        _ ≤ exp ((t * R) ^ 2 / 2) := Real.cosh_le_exp_half_sq _
        _ = exp ((R ^ 2) * t ^ 2 / 2) := by ring_nf
end HansonWright
