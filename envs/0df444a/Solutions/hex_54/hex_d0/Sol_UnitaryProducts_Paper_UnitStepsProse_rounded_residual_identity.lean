-- Prove2me | solution 1 for UnitaryProducts.Paper.UnitStepsProse.rounded_residual_identity
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:38:30.175167+00:00
-- url     : https://prove2.me/submissions/f9b3bc93-54d1-49d1-963e-b59101b311e7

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
public import Theorems.hex_12.hex_d9.Thm_UnitaryProducts_Paper_UnitStepsProse_rounded_path_sub_eq_integral
public import Theorems.hex_a3.hex_dd.Thm_UnitaryProducts_Prose_rounded_residual_of_remainder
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
variable {d : ℕ}
local notation "𝕄" => Matrix (Fin d) (Fin d) ℂ
namespace UnitaryProducts.Paper.UnitStepsProse
theorem _root_.solution {H Hd : ℝ → 𝕄} {N : ℕ} (hN : 0 < N) (T : ℝ)
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hc : ContinuousOn Hd (Icc (0 : ℝ) 1)) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (r : ℝ) (Y : 𝕄) :
    T • H s - T • H (sample N s) -
        (((N : ℝ) * s - clock (N * s)) • ((T / N) • Hd (r / N)) - I • (T • (H (r / N) * Y - Y * H
          (r / N)))) -
        I • (T • (H s * Y - Y * H (sample N s))) =
      T • (∫ u in sample N s..s, Hd u - Hd (r / N)) -
        I • (T • ((H s - H (r / N)) * Y)) +
        I • (T • (Y * (H (sample N s) - H (r / N)))) := by
  have hp := rounded_path_sub_eq_integral hN T hd hc hs
  have hi : IntervalIntegrable Hd volume (sample N s) s :=
    (hc.mono (uIcc_subset_Icc (sample_mem (N := N) hs) hs)).intervalIntegrable
  have hrem : T • H s - T • H (sample N s) -
      ((N : ℝ) * s - clock (N * s)) • ((T / N) • Hd (r / N)) =
      T • (∫ u in sample N s..s, Hd u - Hd (r / N)) := by
    rw [intervalIntegral.integral_sub hi intervalIntegrable_const,
      intervalIntegral.integral_const, smul_sub, ← hp.1, hp.2]
    simp only [smul_smul, div_eq_mul_inv]
    module
  have hode :
      (((N : ℝ) * s - clock (N * s)) • ((T / N) • Hd (r / N)) -
        I • (T • (H (r / N) * Y - Y * H (r / N)))) +
        I • ((T • H (r / N)) * Y - Y * (T • H (r / N))) =
      ((N : ℝ) * s - clock (N * s)) • ((T / N) • Hd (r / N)) := by
    simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    abel
  have he := Prose.rounded_residual_of_remainder
    (T • H s) (T • H (sample N s)) (T • H (r / N))
    ((T / N) • Hd (r / N)) Y
    (((N : ℝ) * s - clock (N * s)) • ((T / N) • Hd (r / N)) -
      I • (T • (H (r / N) * Y - Y * H (r / N))))
    (T • (∫ u in sample N s..s, Hd u - Hd (r / N)))
    ((N : ℝ) * s - clock (N * s)) hrem hode
  simpa only [smul_mul_assoc, mul_smul_comm, ← smul_sub] using he
end UnitaryProducts.Paper.UnitStepsProse
