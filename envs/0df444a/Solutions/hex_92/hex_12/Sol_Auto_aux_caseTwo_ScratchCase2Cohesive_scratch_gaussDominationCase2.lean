-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_gaussDominationCase2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:12:11.401671+00:00
-- url     : https://prove2.me/submissions/9a6f054e-f229-4170-85fe-6f92358b4244

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_59.hex_fc.Thm_Auto_aux_C_hKernelDerivativeEstimateGaussianDomination_nonneg
public import Theorems.hex_d6.hex_00.Thm_Auto_aux_gaussianDominationWeight_nonneg
public import Theorems.hex_40.hex_ed.Thm_Auto_aux_dominatingGaussianTerm_nonneg
public import Theorems.hex_4c.hex_c8.Thm_Auto_aux_finite_dyadic_gaussian_series
public import Theorems.hex_90.hex_8f.Thm_Auto_aux_caseTwo_ScratchCase2Witness_caseTwoSlotNat_spaced
public import Theorems.hex_16.hex_af.Thm_Auto_aux_caseTwo_ScratchCase2Witness_caseTwo_witness_side_conditions
public import Theorems.hex_cf.hex_f8.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwoLambda_spaced
public import Theorems.hex_b6.hex_c6.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwoLambda_within
public import Theorems.hex_04.hex_93.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_preGaussian_bound
public import Theorems.hex_4c.hex_26.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_slot_sum_gaussian_majorant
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
open Auto.aux_caseTwo
open Auto.aux_caseTwo.ScratchCase2Cohesive
open ScratchCase2Witness
namespace Auto.aux_caseTwo.ScratchCase2Cohesive
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (i : Fin γ.k)
    (ι : MultiplierIndex γ) (hnegative : ι.1.1 < 0) (_hvertical : ι.1.2 = 0) :
    aux_GaussianDominationConclusion γ hkn i ι C_gaussDominationCase2 := by
  classical
  rcases ScratchCase2Witness.caseTwo_witness_side_conditions γ i
    (scratch_caseTwoLambda γ ι i) ι.1.1.natAbs
    (scratch_caseTwoLambda_spaced γ ι i)
    (scratch_caseTwoLambda_within γ ι i hnegative) with
    ⟨hcard, hscales, hdistance⟩
  have hbaseScales : ∀ b ∈ ScratchCase2Witness.caseTwoB, ∀ r : Fin 2,
      SpacedSequence
        ((ScratchCase2Witness.caseTwoSlotNat γ i (scratch_caseTwoLambda γ ι i) b).1 r) := by
    intro b hb r
    exact ScratchCase2Witness.caseTwoSlotNat_spaced γ i (scratch_caseTwoLambda γ ι i)
      (scratch_caseTwoLambda_spaced γ ι i) b r
  have htail := aux_finite_dyadic_gaussian_series ScratchCase2Witness.caseTwoB
    (fun b => (ScratchCase2Witness.caseTwoSlotNat γ i (scratch_caseTwoLambda γ ι i) b).1)
    hbaseScales
    (ScratchCase2Witness.caseTwoOrientation γ i (scratch_caseTwoLambda γ ι i))
    (ScratchCase2Witness.caseTwoScales γ i (scratch_caseTwoLambda γ ι i)) (by
      intro b hb m r k
      rfl)
  refine ⟨{
    B := ScratchCase2Witness.caseTwoB
    card_le := hcard
    orientation := ScratchCase2Witness.caseTwoOrientation γ i (scratch_caseTwoLambda γ ι i)
    scales := ScratchCase2Witness.caseTwoScales γ i (scratch_caseTwoLambda γ ι i)
    scales_in_A := hscales
    distance_bound := hdistance
    estimate := ?_
    series_summable := htail.1
    series_integrable := htail.2
  }⟩
  intro j v
  let T : ℝ := ∑' m : Fin 2 → ℕ, aux_gaussianDominationWeight m *
    ∑ b ∈ ScratchCase2Witness.caseTwoB,
      aux_dominatingGaussianTerm
        (ScratchCase2Witness.caseTwoScales γ i (scratch_caseTwoLambda γ ι i) b m)
        (ScratchCase2Witness.caseTwoOrientation γ i (scratch_caseTwoLambda γ ι i) b) j v
  have hpre := scratch_caseTwo_preGaussian_bound γ hkn ι i j v hnegative
  have hslot := scratch_caseTwo_slot_sum_gaussian_majorant γ ι i j v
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
      (ScratchCase2Witness.caseTwoScales γ i (scratch_caseTwoLambda γ ι i) b m)
      (hscales b hb m)
      (ScratchCase2Witness.caseTwoOrientation γ i (scratch_caseTwoLambda γ ι i) b) j v
  have hloss : 0 ≤ Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) :=
    Real.rpow_nonneg (by norm_num) _
  have hDbase : 0 ≤ C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3 *
      C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 := by
    exact mul_nonneg (mul_nonneg (mul_nonneg hstd hfour) htri) htwo
  have hcoefbase : 0 ≤ C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3 *
      C_hKernelDerivativeEstimateGaussianDomination * C_bumpTriangle 1 1 2 2 *
      C_twoBumpEstimate 2 2 := by
    exact mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg hstd hfour)
      aux_C_hKernelDerivativeEstimateGaussianDomination_nonneg) htri) htwo
  have hbase : 0 ≤ C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3 *
      C_hKernelDerivativeEstimateGaussianDomination * C_bumpTriangle 1 1 2 2 *
      C_twoBumpEstimate 2 2 * Real.exp (2 * Real.pi) *
      Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) * T := by
    exact mul_nonneg
      (mul_nonneg
        (mul_nonneg hcoefbase (Real.exp_pos _).le)
        hloss)
      hT
  have hprecoeff : 0 ≤ C_hKernelDerivativeEstimateGaussianDomination *
      ((27 * C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3 *
        C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2) *
        Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2)) := by
    have h27D : 0 ≤ (27 : ℝ) *
        (C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3 *
          C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2) :=
      mul_nonneg (by norm_num) hDbase
    have hD : 0 ≤ 27 * C_standardBumpPropertiesTilde 0 3 *
        C_fourScaleGaussianKernel 3 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 := by
      convert h27D using 1; ring
    exact mul_nonneg aux_C_hKernelDerivativeEstimateGaussianDomination_nonneg
      (mul_nonneg hD hloss)
  calc
    |nMultiplier γ hkn ι i j v| ≤
        C_hKernelDerivativeEstimateGaussianDomination *
          ((27 * C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3 *
            C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2) *
            Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2)) *
          ∑ b ∈ ScratchCase2Witness.caseTwoB,
            aux_kernelBracketProduct
              (ScratchCase2Witness.caseTwoSlotNat γ i
                (scratch_caseTwoLambda γ ι i) b) j v := hpre
    _ ≤ C_hKernelDerivativeEstimateGaussianDomination *
          ((27 * C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3 *
            C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2) *
            Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2)) *
          ((8 * Real.exp (2 * Real.pi)) * T) := by
      apply mul_le_mul_of_nonneg_left hslot hprecoeff
    _ = (216 : ℝ) *
        (C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3 *
          C_hKernelDerivativeEstimateGaussianDomination * C_bumpTriangle 1 1 2 2 *
          C_twoBumpEstimate 2 2 * Real.exp (2 * Real.pi) *
          Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) * T) := by ring
    _ ≤ (3 * (2 : ℝ) ^ (7 : ℕ)) *
        (C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3 *
          C_hKernelDerivativeEstimateGaussianDomination * C_bumpTriangle 1 1 2 2 *
          C_twoBumpEstimate 2 2 * Real.exp (2 * Real.pi) *
          Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) * T) :=
      mul_le_mul_of_nonneg_right (by norm_num) hbase
    _ = C_gaussDominationCase2 *
        Real.rpow 2 (-((ι.1.1.natAbs : ℕ) : ℝ) / 2) * T := by
      unfold C_gaussDominationCase2
      ring
    _ = _ := by rfl
end Auto.aux_caseTwo.ScratchCase2Cohesive
