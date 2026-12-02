-- Prove2me | solution 1 for UnitaryProducts.Paper.UnitStepsProse.local_taylor_integral
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T22:52:40.785686+00:00
-- url     : https://prove2.me/submissions/10d593f8-3be9-4b6e-9cc7-356c1a3de1a2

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
public import Theorems.hex_1b.hex_e8.Thm_UnitaryProducts_Paper_UnitStepsProse_hasDerivWithinAt_local_hamiltonian
public import Theorems.hex_0f.hex_97.Thm_UnitaryProducts_Paper_UnitStepsProse_taylor_remainder_eq_integral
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
theorem _root_.solution {H Hd : ℝ → 𝕄} {T n j τ : ℝ}
    (hd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivWithinAt H (Hd s) (Icc 0 1) s)
    (hc : ContinuousOn Hd (Icc (0 : ℝ) 1))
    (hj : j / n ∈ Icc (0 : ℝ) 1) (ht : (j + τ) / n ∈ Icc (0 : ℝ) 1) :
    (T / n) • H ((j + τ) / n) - (T / n) • H (j / n) -
        τ • ((T / n ^ 2) • Hd (j / n)) =
      ∫ σ in (0 : ℝ)..τ, (T / n ^ 2) • Hd ((j + σ) / n) -
        (T / n ^ 2) • Hd (j / n) := by
  let f : ℝ → ℝ := fun σ ↦ (j + σ) / n
  let K : ℝ → 𝕄 := fun σ ↦ (T / n) • H (f σ)
  let Kd : ℝ → 𝕄 := fun σ ↦ (T / n ^ 2) • Hd (f σ)
  have hmap : MapsTo f (uIcc (0 : ℝ) τ) (Icc (0 : ℝ) 1) := by
    intro σ hσ
    apply (uIcc_subset_Icc hj ht)
    by_cases hn : 0 ≤ n
    · have hf : Monotone f := fun a b hab ↦
        div_le_div_of_nonneg_right (by simpa only [add_comm] using add_le_add_left hab j) hn
      simpa only [f, add_zero] using hf.image_uIcc_subset ⟨σ, hσ, rfl⟩
    · have hf : Antitone f := by
        intro a b hab
        simpa only [f, div_eq_mul_inv] using
          mul_le_mul_of_nonpos_right (by simpa only [add_comm] using add_le_add_left hab j)
            (inv_nonpos.mpr (le_of_lt (lt_of_not_ge hn)))
      simpa only [f, add_zero] using hf.image_uIcc_subset ⟨σ, hσ, rfl⟩
  have hK : ∀ σ ∈ uIcc (0 : ℝ) τ, HasDerivWithinAt K (Kd σ) (uIcc 0 τ) σ := by
    intro σ hσ
    exact hasDerivWithinAt_local_hamiltonian T n j σ (hd _ (hmap hσ)) hmap
  have hKd : ContinuousOn Kd (uIcc (0 : ℝ) τ) :=
    ((hc.comp ((continuous_const.add continuous_id).div_const n).continuousOn hmap).const_smul
      (T / n ^ 2)).congr fun _ _ ↦ rfl
  have hr := taylor_remainder_eq_integral hK hKd
    (left_mem_uIcc : (0 : ℝ) ∈ uIcc (0 : ℝ) τ)
    (right_mem_uIcc : τ ∈ uIcc (0 : ℝ) τ)
  simpa only [K, Kd, f, add_zero, sub_zero] using hr
end UnitaryProducts.Paper.UnitStepsProse
