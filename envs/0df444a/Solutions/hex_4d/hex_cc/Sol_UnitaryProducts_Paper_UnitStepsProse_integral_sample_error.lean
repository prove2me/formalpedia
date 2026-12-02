-- Prove2me | solution 1 for UnitaryProducts.Paper.UnitStepsProse.integral_sample_error
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:52:16.286083+00:00
-- url     : https://prove2.me/submissions/36118ab4-6503-405e-aaf0-acd880ac231b

module
public import Definitions.hex_30.hex_7e.Def_UnitaryProducts_Prose_ResidualAlgebra
public import Definitions.hex_42.hex_c6.Def_UnitaryProducts_Spectral_CircularBands
public import Definitions.hex_e0.hex_4f.Def_UnitaryProducts_Corrector_ScalarEntrySolutions
public import Definitions.hex_b5.hex_51.Def_UnitaryProducts_Evolution_RoundedClockEvolution
public import Definitions.hex_a6.hex_2c.Def_UnitaryProducts_Comparison_EndpointConstants
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Definitions.hex_04.hex_68.Def_UnitaryProducts_Approximation_VariationMain
public import Definitions.hex_09.hex_34.Def_UnitaryProducts_Comparison_EndpointComparison
public import Definitions.hex_4d.hex_03.Def_UnitaryProducts_Corrector_PeriodicFrameDecomposition
public import Mathlib
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Commute
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.Calculus.Deriv.Star
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Block
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.LinearAlgebra.Eigenspace.Matrix
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Tactic.FinCases
public import Definitions.hex_26.hex_5d.Def_UnitaryProducts_Approximation_JRSComparison
public import Definitions.hex_65.hex_55.Def_UnitaryProducts_Comparison_DiscreteAdiabatic
public import Definitions.hex_e1.hex_cc.Def_UnitaryProducts_Corrector_CommutatorRegularity
public import Definitions.hex_52.hex_56.Def_UnitaryProducts_Corrector_IntegratedComparison
public import Definitions.hex_9b.hex_90.Def_UnitaryProducts_Corrector_PowerSeries
public import Definitions.hex_0b.hex_6e.Def_UnitaryProducts_Matrix_ExponentialEigenvectors
public import Definitions.hex_03.hex_29.Def_UnitaryProducts_Corrector_SineBounds
public import Definitions.hex_cb.hex_8e.Def_UnitaryProducts_Evolution_RoundedTransfer
public import Definitions.hex_73.hex_71.Def_UnitaryProducts_Evolution_Simulation
public import Definitions.hex_40.hex_43.Def_UnitaryProducts_Spectral_Weyl
public import Definitions.hex_d8.hex_ac.Def_UnitaryProducts_Walks_Logarithm
public import Definitions.hex_2b.hex_e1.Def_UnitaryProducts_Walks_LogarithmBranch
public import Mathlib.Data.Matrix.Basis
public import Definitions.hex_01.hex_04.Def_UnitaryProducts_Corrector_SeparatedFrameBounds
public import Definitions.hex_ea.hex_ea.Def_UnitaryProducts_Evolution_PartitionIndependent
public import Definitions.hex_18.hex_67.Def_UnitaryProducts_Evolution_Pieces
public import Definitions.hex_5e.hex_20.Def_UnitaryProducts_Evolution_PiecewiseDressedComparison
public import Definitions.hex_80.hex_9e.Def_UnitaryProducts_Corrector_FrameOperator
public import Definitions.hex_16.hex_a8.Def_UnitaryProducts_Walks_LogarithmDerivative
public import Definitions.hex_96.hex_6a.Def_UnitaryProducts_Spectral_ProjectorDistance
public import Definitions.hex_64.hex_3d.Def_UnitaryProducts_Comparison_SpectralWidth
public import Definitions.hex_8b.hex_e5.Def_UnitaryProducts_Corrector_PowerDerivative
public import Definitions.hex_2f.hex_86.Def_UnitaryProducts_Walks_LogHessian
public import Definitions.hex_0f.hex_87.Def_UnitaryProducts_Walks_LogMoving
public import Definitions.hex_4d.hex_8f.Def_UnitaryProducts_Comparison_UnitSteps
public import Definitions.hex_67.hex_ba.Def_UnitaryProducts_Walks_LogarithmDerivativeBounds
public import Definitions.hex_14.hex_1f.Def_UnitaryProducts_Comparison_SharpInT
public import Definitions.hex_d7.hex_e6.Def_UnitaryProducts_Corrector_FrameMultiplier
public import Definitions.hex_b3.hex_4f.Def_UnitaryProducts_Corrector_FrameBounds
public import Mathlib.Algebra.Order.Round
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import Definitions.hex_df.hex_78.Def_UnitaryProducts_Corrector_PeriodicCharacterization
public import Definitions.hex_73.hex_7e.Def_UnitaryProducts_Prose_UnitStepsCorrector
public import Theorems.hex_fc.hex_a0.Thm_UnitaryProducts_Paper_UnitStepsProse_clock_error_periodic
public import Theorems.hex_7c.hex_ce.Thm_UnitaryProducts_Paper_UnitStepsProse_clock_error_integrable
public import Theorems.hex_4b.hex_81.Thm_UnitaryProducts_Paper_UnitStepsProse_integral_clock_error_one
public import Theorems.hex_c6.hex_97.Thm_UnitaryProducts_inverseLevelTime_last
public import Theorems.hex_b6.hex_33.Thm_UnitaryProducts_inverseLevelTime_zero
public import Theorems.hex_6f.hex_fd.Thm_UnitaryProducts_variationGauge_self
attribute [local simp] UnitaryProducts.inverseLevelTime_last
attribute [local simp] UnitaryProducts.inverseLevelTime_zero
attribute [local simp] UnitaryProducts.variationGauge_self



set_option autoImplicit true
@[expose] public section
public section
open scoped BigOperators Matrix.Norms.L2Operator Topology
open Set MeasureTheory Complex Real Filter
noncomputable section
open UnitaryProducts UnitaryProducts.Paper
open UnitaryProducts.Paper.UnitStepsProse
namespace UnitaryProducts.Paper.UnitStepsProse
theorem _root_.solution {N : ℕ} (hN : 0 < N) :
    (∫ s in (0 : ℝ)..1, |sample N s - s|) = 1 / (4 * N) := by
  have hn : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hp := clock_error_periodic.intervalIntegral_add_zsmul_eq (N : ℤ) 0
    clock_error_integrable
  simp only [zero_add, zsmul_eq_mul, Int.cast_natCast, mul_one] at hp
  rw [integral_clock_error_one] at hp
  have hsample : (fun s : ℝ ↦ |sample N s - s|) =
      fun s ↦ |(clock (N * s) : ℝ) - N * s| / N := by
    funext s
    rw [sample, div_sub' hn.ne', abs_div, abs_of_pos hn]
  -- One factor 1/N is the sampling error; the second comes from changing variables.
  rw [hsample, intervalIntegral.integral_div,
    intervalIntegral.integral_comp_mul_left (fun x : ℝ ↦ |(clock x : ℝ) - x|) hn.ne']
  simp only [mul_zero, mul_one, smul_eq_mul]
  rw [hp] -- N periods, each with clock-error integral 1/4.
  field_simp
end UnitaryProducts.Paper.UnitStepsProse
