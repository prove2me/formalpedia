-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_estimate_from_side_conditions
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:11:11.006947+00:00
-- url     : https://prove2.me/submissions/96ad3d40-9e8e-47e6-9577-6ab43742a28c

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_20.hex_2b.Thm_Auto_aux_C_hKernelEstimateGaussianDomination_nonneg
public import Theorems.hex_d6.hex_00.Thm_Auto_aux_gaussianDominationWeight_nonneg
public import Theorems.hex_40.hex_ed.Thm_Auto_aux_dominatingGaussianTerm_nonneg
public import Theorems.hex_41.hex_de.Thm_Auto_aux_caseThree_scratch_caseThreeLambdaMinus_spaced
public import Theorems.hex_b9.hex_4d.Thm_Auto_aux_caseThree_scratch_caseThreeLambdaPlus_spaced
public import Theorems.hex_fe.hex_19.Thm_Auto_aux_caseThree_scratch_caseThree_u0_coefficient_nonneg
public import Theorems.hex_a6.hex_6a.Thm_Auto_aux_caseThree_scratch_caseThree_preGaussian_bound
public import Theorems.hex_b1.hex_97.Thm_Auto_aux_caseThree_scratch_caseThree_slot_sum_gaussian_majorant
public import Theorems.hex_bd.hex_58.Thm_Auto_aux_C_gaussianBumpEstimate_nonneg
public import Theorems.hex_0a.hex_02.Thm_Auto_aux_C_secondGaussianEstimate_nonneg


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseThree
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
open scoped BigOperators ENNReal Real FourierTransform
open scoped BigOperators ENNReal Real FourierTransform
open aux_caseTwo.ScratchCase2Witness
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
namespace Auto.aux_caseThree
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (hzero : ι.1.1 = 0)
    (hscales : ∀ b ∈ scratch_caseThreeB, ∀ m : Fin 2 → ℕ, ∀ r : Fin 2,
      SpacedSequence
        (scratch_caseThreeScales γ i (scratch_caseThreeLambdaMinus γ ι i)
          (scratch_caseThreeLambdaPlus γ ι i) b m r))
    (j : ℤ) (v : RealPlane) :
    |nMultiplier γ hkn ι i j v| ≤
      C_gaussDominationCase3 *
        Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) *
        ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
          ∑ b ∈ scratch_caseThreeB,
            aux_dominatingGaussianTerm
              (scratch_caseThreeScales γ i (scratch_caseThreeLambdaMinus γ ι i)
                (scratch_caseThreeLambdaPlus γ ι i) b m)
              (scratch_caseThreeOrientation γ i (scratch_caseThreeLambdaMinus γ ι i)
                (scratch_caseThreeLambdaPlus γ ι i) b) j v := by
  let lamMinus : ℤ → ℝ := scratch_caseThreeLambdaMinus γ ι i
  let lamPlus : ℤ → ℝ := scratch_caseThreeLambdaPlus γ ι i
  let T : ℝ := ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
    ∑ b ∈ scratch_caseThreeB,
      aux_dominatingGaussianTerm
        (scratch_caseThreeScales γ i lamMinus lamPlus b m)
        (scratch_caseThreeOrientation γ i lamMinus lamPlus b) j v
  have hminus : SpacedSequence lamMinus := by
    simpa [lamMinus] using scratch_caseThreeLambdaMinus_spaced γ ι i
  have hplus : SpacedSequence lamPlus := by
    simpa [lamPlus] using scratch_caseThreeLambdaPlus_spaced γ ι i
  have hpre := scratch_caseThree_preGaussian_bound γ hkn ι i j v hzero
  have hslot := scratch_caseThree_slot_sum_gaussian_majorant γ i lamMinus lamPlus
    hminus hplus j v
  have hstd : 0 ≤ C_standardBumpPropertiesTilde 0 2 := by
    rw [show C_standardBumpPropertiesTilde 0 2 = (2 : ℝ) ^ (18 : ℕ) by
      norm_num [C_standardBumpPropertiesTilde]]
    positivity
  have hfour : 0 ≤ C_fourScaleGaussianKernel 2 := by
    have hgauss : 0 ≤ max (C_gaussianBumpEstimate 0) (C_gaussianBumpEstimate 2) :=
      (aux_C_gaussianBumpEstimate_nonneg 0).trans (le_max_left _ _)
    have hsecond : 0 ≤ max (C_secondGaussianEstimate 0) (C_secondGaussianEstimate 2) :=
      (aux_C_secondGaussianEstimate_nonneg 0).trans (le_max_left _ _)
    unfold C_fourScaleGaussianKernel C_smoothDecay2
    exact add_nonneg
      (mul_nonneg (mul_nonneg (by positivity) (by positivity)) hgauss)
      (mul_nonneg (by positivity) hsecond)
  have htri : 0 ≤ C_bumpTriangle 1 1 2 2 := by
    norm_num [C_bumpTriangle, C_bumpTriangleTilde, Real.rpow_natCast]
  have htwo : 0 ≤ C_twoBumpEstimate 2 2 := by
    norm_num [C_twoBumpEstimate]
  have hT : 0 ≤ T := by
    dsimp [T]
    apply tsum_nonneg
    intro m
    apply mul_nonneg (aux_gaussianDominationWeight_nonneg m)
    apply Finset.sum_nonneg
    intro b hb
    exact aux_dominatingGaussianTerm_nonneg
      (scratch_caseThreeScales γ i lamMinus lamPlus b m)
      (by simpa [lamMinus, lamPlus] using hscales b hb m)
      (scratch_caseThreeOrientation γ i lamMinus lamPlus b) j v
  have hprecoeff : 0 ≤
      (C_standardBumpPropertiesTilde 0 2 * C_fourScaleGaussianKernel 2) *
        C_hKernelEstimateGaussianDomination *
        (9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2) := by
    exact mul_nonneg
      (mul_nonneg (mul_nonneg hstd hfour) aux_C_hKernelEstimateGaussianDomination_nonneg)
      scratch_caseThree_u0_coefficient_nonneg
  have hbase : 0 ≤
      C_standardBumpPropertiesTilde 0 2 * C_fourScaleGaussianKernel 2 *
        C_hKernelEstimateGaussianDomination * C_bumpTriangle 1 1 2 2 *
          C_twoBumpEstimate 2 2 * Real.exp (2 * Real.pi) * T := by
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg
          (mul_nonneg
            (mul_nonneg (mul_nonneg hstd hfour)
              aux_C_hKernelEstimateGaussianDomination_nonneg) htri) htwo)
        (Real.exp_pos _).le)
      hT
  calc
    |nMultiplier γ hkn ι i j v| ≤
        (C_standardBumpPropertiesTilde 0 2 * C_fourScaleGaussianKernel 2) *
          C_hKernelEstimateGaussianDomination *
          (9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2) *
          ((8 * Real.exp (2 * Real.pi)) * T) := by
      apply hpre.trans
      apply mul_le_mul_of_nonneg_left hslot hprecoeff
    _ = (72 : ℝ) *
        (C_standardBumpPropertiesTilde 0 2 * C_fourScaleGaussianKernel 2 *
          C_hKernelEstimateGaussianDomination * C_bumpTriangle 1 1 2 2 *
            C_twoBumpEstimate 2 2 * Real.exp (2 * Real.pi) * T) := by ring
    _ ≤ (2 : ℝ) ^ (7 : ℕ) *
        (C_standardBumpPropertiesTilde 0 2 * C_fourScaleGaussianKernel 2 *
          C_hKernelEstimateGaussianDomination * C_bumpTriangle 1 1 2 2 *
            C_twoBumpEstimate 2 2 * Real.exp (2 * Real.pi) * T) :=
      mul_le_mul_of_nonneg_right (by norm_num) hbase
    _ = C_gaussDominationCase3 * T := by
      unfold C_gaussDominationCase3
      ring
    _ = _ := by
      dsimp [T, lamMinus, lamPlus]
      rw [show ι.1.1.natAbs = 0 by simp [hzero]]
      norm_num only [Nat.cast_zero, neg_zero, zero_div, Real.rpow_zero, mul_one]
end Auto.aux_caseThree
