-- Prove2me | solution 1 for UnitaryProducts.Paper.UnitStepsProse.integral_rounded_discrepancy_of_measurable
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:53:14.315774+00:00
-- url     : https://prove2.me/submissions/37b65319-1e9d-4b11-9a48-99e1d1e04d0c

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
public import Theorems.hex_a5.hex_c6.Thm_UnitaryProducts_Paper_UnitStepsProse_sample_mem
public import Theorems.hex_7c.hex_ce.Thm_UnitaryProducts_Paper_UnitStepsProse_clock_error_integrable
public import Theorems.hex_4d.hex_cc.Thm_UnitaryProducts_Paper_UnitStepsProse_integral_sample_error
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
theorem _root_.solution {E : Type*} [NormedAddCommGroup E]
    {H : ℝ → E} {N : ℕ} (hN : 0 < N) {L : ℝ}
    (hL : ∀ x ∈ Icc (0 : ℝ) 1, ∀ s ∈ Icc (0 : ℝ) 1,
      ‖H x - H s‖ ≤ L * |x - s|)
    (hm : AEStronglyMeasurable (fun s ↦ ‖H (sample N s) - H s‖)
      (volume.restrict (Icc (0 : ℝ) 1))) :
    (∫ s in (0 : ℝ)..1, ‖H (sample N s) - H s‖) ≤ L / (4 * N) := by
  have hi : IntervalIntegrable (fun s ↦ L * |sample N s - s|) volume 0 1 := by
    simp_rw [sample, div_sub' (Nat.cast_ne_zero.mpr hN.ne' : (N : ℝ) ≠ 0),
      abs_div, abs_of_nonneg (Nat.cast_nonneg N : (0 : ℝ) ≤ N)]
    simpa only [zero_div, div_self (show (N : ℝ) ≠ 0 from Nat.cast_ne_zero.mpr hN.ne')] using
      (((clock_error_integrable 0 N).comp_mul_left (c := (N : ℝ))).div_const (N : ℝ)).const_mul L
  have hbound : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖H (sample N s) - H s‖ ≤ L * |sample N s - s| :=
    fun s hs ↦ hL _ (sample_mem (N := N) hs) _ hs
  have hf : IntervalIntegrable (fun s ↦ ‖H (sample N s) - H s‖) volume 0 1 := by
    apply hi.mono_fun'
    · exact hm.mono_set (by simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using
        (Ioc_subset_Icc_self : Ioc (0 : ℝ) 1 ⊆ Icc 0 1))
    · refine ae_restrict_of_forall_mem measurableSet_uIoc fun s hs ↦ ?_
      rw [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hs
      simpa only [norm_norm] using hbound s (Ioc_subset_Icc_self hs)
  calc (∫ s in (0 : ℝ)..1, ‖H (sample N s) - H s‖)
      ≤ ∫ s in (0 : ℝ)..1, L * |sample N s - s| :=
        intervalIntegral.integral_mono_on (by norm_num) hf hi hbound
    _ = L / (4 * N) := by
      rw [intervalIntegral.integral_const_mul, integral_sample_error hN]; ring
end UnitaryProducts.Paper.UnitStepsProse
