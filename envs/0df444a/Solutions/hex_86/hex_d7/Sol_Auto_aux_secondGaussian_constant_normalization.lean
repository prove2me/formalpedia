-- Prove2me | solution 1 for Auto.aux_secondGaussian_constant_normalization
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:32:29.639522+00:00
-- url     : https://prove2.me/submissions/a6904793-8878-481f-b19e-f931fbaaae6c

module
public import Definitions.hex_e0.hex_2b.Def_LeanNct_Auto_Preliminaries_Gaussians
public import Definitions.hex_c0.hex_5a.Def_LeanNct_Auto_Preliminaries_Notation
public import Mathlib.Analysis.Calculus.IteratedDeriv.FaaDiBruno
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Theorems.hex_8e.hex_c6.Thm_Auto_aux_gaussianBumpEstimate_qpow_eq_rpow

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter
open scoped BigOperators FourierTransform Real RealInnerProductSpace Convolution Pointwise
open scoped EuclideanSpace
noncomputable section
namespace Auto
theorem _root_.solution (N : ℕ) (c : ℝ) :
    ((2 * Real.pi)⁻¹ : ℝ) ^ N *
      (8 * c * ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * (2 * Real.pi) ^ l *
        C_gaussianBumpEstimate l * C_faaDiBruno (N - l)) =
      c * C_secondGaussianEstimate N := by
  have hsum :
      (∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * (2 * Real.pi) ^ l *
        C_gaussianBumpEstimate l * C_faaDiBruno (N - l)) =
      ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * (2 * Real.pi) ^ l *
        (C_gaussianBumpEstimate l * C_faaDiBruno (N - l)) := by
    apply Finset.sum_congr rfl
    intro l _
    ring
  have hsum' :
      (∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) *
        Real.rpow (2 * Real.pi) ((l : ℝ) - N) *
          (C_gaussianBumpEstimate l * C_faaDiBruno (N - l))) =
      ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) *
        Real.rpow (2 * Real.pi) ((l : ℝ) - N) * C_gaussianBumpEstimate l *
          C_faaDiBruno (N - l) := by
    apply Finset.sum_congr rfl
    intro l _
    ring
  calc
    ((2 * Real.pi)⁻¹ : ℝ) ^ N *
        (8 * c * ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * (2 * Real.pi) ^ l *
          C_gaussianBumpEstimate l * C_faaDiBruno (N - l)) =
        8 * c * (((2 * Real.pi)⁻¹ : ℝ) ^ N *
          ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * (2 * Real.pi) ^ l *
            C_gaussianBumpEstimate l * C_faaDiBruno (N - l)) := by ring
    _ = 8 * c * (((2 * Real.pi)⁻¹ : ℝ) ^ N *
          ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) * (2 * Real.pi) ^ l *
            (C_gaussianBumpEstimate l * C_faaDiBruno (N - l))) := by rw [hsum]
    _ = 8 * c * ∑ l ∈ Finset.range (N + 1), (N.choose l : ℝ) *
          Real.rpow (2 * Real.pi) ((l : ℝ) - N) *
            (C_gaussianBumpEstimate l * C_faaDiBruno (N - l)) := by
      rw [Finset.mul_sum]
      apply congrArg (fun z : ℝ => 8 * c * z)
      apply Finset.sum_congr rfl
      intro l _
      have hbase : 0 < 2 * Real.pi := by positivity
      have hmul : ((2 * Real.pi)⁻¹ : ℝ) ^ N * (2 * Real.pi) ^ l =
          Real.rpow (2 * Real.pi) ((l : ℝ) - N) := by
        calc
          ((2 * Real.pi)⁻¹ : ℝ) ^ N * (2 * Real.pi) ^ l =
              Real.rpow (2 * Real.pi) (-(N : ℝ)) * Real.rpow (2 * Real.pi) (l : ℝ) := by
            rw [aux_gaussianBumpEstimate_qpow_eq_rpow]
            congr 1
            exact (Real.rpow_natCast (2 * Real.pi) l).symm
          _ = Real.rpow (2 * Real.pi) (-(N : ℝ) + (l : ℝ)) :=
            (Real.rpow_add hbase _ _).symm
          _ = Real.rpow (2 * Real.pi) ((l : ℝ) - N) := by
            congr 1
            ring
      rw [show ((2 * Real.pi)⁻¹ : ℝ) ^ N *
          ((N.choose l : ℝ) * (2 * Real.pi) ^ l *
            (C_gaussianBumpEstimate l * C_faaDiBruno (N - l))) =
          (N.choose l : ℝ) * (((2 * Real.pi)⁻¹ : ℝ) ^ N * (2 * Real.pi) ^ l) *
            (C_gaussianBumpEstimate l * C_faaDiBruno (N - l)) by ring,
        hmul]
    _ = c * C_secondGaussianEstimate N := by
      rw [hsum', C_secondGaussianEstimate]
      ring
end Auto
