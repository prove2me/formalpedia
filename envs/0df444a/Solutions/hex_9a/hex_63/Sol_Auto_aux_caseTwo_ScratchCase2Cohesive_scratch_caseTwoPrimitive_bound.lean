-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwoPrimitive_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:05:59.403162+00:00
-- url     : https://prove2.me/submissions/5a3ae84f-1601-42c0-b8ef-ad22f177fa04

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_23.hex_2c.Thm_Auto_aux_caseTwo_scratch_primitive_Iic_bound
public import Theorems.hex_b5.hex_f5.Thm_Auto_aux_caseTwo_scratch_nMultiplierRho_negative_decay_bound_collapsed
public import Theorems.hex_b6.hex_22.Thm_Auto_aux_caseTwo_scratch_nMultiplierRho_negative_integral_zero
public import Theorems.hex_bd.hex_58.Thm_Auto_aux_C_gaussianBumpEstimate_nonneg
public import Theorems.hex_0a.hex_02.Thm_Auto_aux_C_secondGaussianEstimate_nonneg
public import Theorems.hex_84.hex_15.Thm_Auto_aux_memW0_integrable_of_addHaar
public import Theorems.hex_27.hex_d2.Thm_Auto_nMultiplierRho_memW0


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Cohesive
open ScratchCase2Witness
namespace Auto.aux_caseTwo.ScratchCase2Cohesive
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ) (i : Fin γ.k) (j : ℤ)
    (hnegative : ι.1.1 < 0) (p : ℝ) :
    |scratch_caseTwoPrimitive γ hkn ι i j p| ≤
      ((3 / 2 : ℝ) * C_standardBumpPropertiesTilde 0 3 *
        C_fourScaleGaussianKernel 3) * scratch_caseTwoLambda γ ι i j *
        scaledBracketBump 2 (scratch_caseTwoLambda γ ι i j) p := by
  let A : ℝ := 3 * C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3
  let lam : ℝ := scratch_caseTwoLambda γ ι i j
  have hlam : 0 < lam := by
    dsimp [lam, scratch_caseTwoLambda]
    exact mul_pos (zpow_pos (by norm_num) _)
      ((γ.scales_spaced i 1) _).1
  have hA : 0 ≤ A := by
    dsimp [A]
    have hstd : 0 ≤ C_standardBumpPropertiesTilde 0 3 := by
      rw [show C_standardBumpPropertiesTilde 0 3 = (2 : ℝ) ^ (33 : ℕ) by
        norm_num [C_standardBumpPropertiesTilde]]
      positivity
    have hfour : 0 ≤ C_fourScaleGaussianKernel 3 := by
      have hgauss : 0 ≤ max (C_gaussianBumpEstimate 0) (C_gaussianBumpEstimate 3) :=
        (aux_C_gaussianBumpEstimate_nonneg 0).trans (le_max_left _ _)
      have hsecond : 0 ≤ max (C_secondGaussianEstimate 0) (C_secondGaussianEstimate 3) :=
        (aux_C_secondGaussianEstimate_nonneg 0).trans (le_max_left _ _)
      unfold C_fourScaleGaussianKernel C_smoothDecay2
      exact add_nonneg
        (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hgauss)
        (mul_nonneg (by positivity) hsecond)
    positivity
  have hrho : Integrable (nMultiplierRho γ hkn ι i j) :=
    Auto.aux_memW0_integrable_of_addHaar
      (nMultiplierRho_memW0 γ hkn ι i j)
  have hzero : ι.1.1 ≠ 0 := ne_of_lt hnegative
  have hdecay (x : ℝ) : |nMultiplierRho γ hkn ι i j x| ≤
      A * scaledBracketBump 3 lam x := by
    simpa [A, lam, scratch_caseTwoLambda, mul_assoc] using
      scratch_nMultiplierRho_negative_decay_bound_collapsed γ hkn ι i j hzero hnegative x
  have htail := scratch_primitive_Iic_bound A lam hA hlam hrho
    (scratch_nMultiplierRho_negative_integral_zero γ hkn ι i j hzero hnegative)
    hdecay p
  change |∫ x : ℝ in Set.Iic p, nMultiplierRho γ hkn ι i j x| ≤ _
  calc
    |∫ x : ℝ in Set.Iic p, nMultiplierRho γ hkn ι i j x| ≤
        (A / 2) * lam * scaledBracketBump 2 lam p := htail
    _ = _ := by dsimp [A, lam]; ring
end Auto.aux_caseTwo.ScratchCase2Cohesive
