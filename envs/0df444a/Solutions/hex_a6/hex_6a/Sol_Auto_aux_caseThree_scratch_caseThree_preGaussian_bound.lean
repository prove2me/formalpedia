-- Prove2me | solution 1 for Auto.aux_caseThree.scratch_caseThree_preGaussian_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:10:13.071001+00:00
-- url     : https://prove2.me/submissions/a709df89-630e-4828-b5d8-cf614f7e4471

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_20.hex_2b.Thm_Auto_aux_C_hKernelEstimateGaussianDomination_nonneg
public import Theorems.hex_43.hex_ff.Thm_Auto_aux_hKernelGaussianMultiset_valid
public import Theorems.hex_da.hex_60.Thm_Auto_aux_caseTwo_scratch_multiset_sum_le_scaled
public import Theorems.hex_41.hex_de.Thm_Auto_aux_caseThree_scratch_caseThreeLambdaMinus_spaced
public import Theorems.hex_b9.hex_4d.Thm_Auto_aux_caseThree_scratch_caseThreeLambdaPlus_spaced
public import Theorems.hex_2c.hex_e8.Thm_Auto_aux_caseThree_scratch_caseThree_outer_raw
public import Theorems.hex_fe.hex_19.Thm_Auto_aux_caseThree_scratch_caseThree_u0_coefficient_nonneg
public import Theorems.hex_3a.hex_3d.Thm_Auto_aux_caseThree_scratch_caseThree_twoLambda_occurrence_to_slots
public import Theorems.hex_23.hex_9e.Thm_Auto_aux_caseThree_scratch_caseThree_multiset_slot_sum_reindex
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
    (i : Fin γ.k) (j : ℤ) (v : RealPlane) (hzero : ι.1.1 = 0) :
    |nMultiplier γ hkn ι i j v| ≤
      (C_standardBumpPropertiesTilde 0 2 * C_fourScaleGaussianKernel 2) *
        C_hKernelEstimateGaussianDomination *
        (9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2) *
        ∑ b ∈ scratch_caseThreeB,
          aux_kernelBracketProduct
            (scratch_caseThreeSlotNat γ i
              (scratch_caseThreeLambdaMinus γ ι i)
              (scratch_caseThreeLambdaPlus γ ι i) b) j v := by
  classical
  let P : Multiset (SequencePair × Fin 2) := aux_hKernelGaussianMultiset γ i
  let lamMinus : ℤ → ℝ := scratch_caseThreeLambdaMinus γ ι i
  let lamPlus : ℤ → ℝ := scratch_caseThreeLambdaPlus γ ι i
  let D : ℝ := 9 * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2
  let S : (SequencePair × Fin 2) → ℝ := fun q =>
    ∑ e : Fin 2, ∑ r : Fin 3,
      scratch_caseThreeSlotTerm (scratch_caseThreeLambda lamMinus lamPlus e) q j v r
  have hminus : SpacedSequence lamMinus := by
    simpa [lamMinus] using scratch_caseThreeLambdaMinus_spaced γ ι i
  have hplus : SpacedSequence lamPlus := by
    simpa [lamPlus] using scratch_caseThreeLambdaPlus_spaced γ ι i
  have hD : 0 ≤ D := scratch_caseThree_u0_coefficient_nonneg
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
  have houter : (P.map fun q =>
      ∫ p : ℝ,
        (scaledBracketBump 2 (lamMinus j) p + scaledBracketBump 2 (lamPlus j) p) *
          aux_kernelBracketProduct q j (v.1 - p, v.2 - p)).sum ≤
      D * (P.map S).sum := by
    apply aux_caseTwo.scratch_multiset_sum_le_scaled
    intro q hq
    have hvalid := aux_hKernelGaussianMultiset_valid γ i q (by simpa [P] using hq)
    have hqsp : ∀ r : Fin 2, SpacedSequence (q.1 r) := by
      intro r
      fin_cases r
      · exact hvalid.1.1
      · exact hvalid.2.1
    simpa [S] using
      scratch_caseThree_twoLambda_occurrence_to_slots lamMinus lamPlus hminus hplus q hqsp j v
  have hraw := scratch_caseThree_outer_raw γ hkn ι i j v hzero
  have hraw' : |nMultiplier γ hkn ι i j v| ≤
      (C_standardBumpPropertiesTilde 0 2 * C_fourScaleGaussianKernel 2) *
        C_hKernelEstimateGaussianDomination *
        (P.map fun q =>
          ∫ p : ℝ,
            (scaledBracketBump 2 (lamMinus j) p + scaledBracketBump 2 (lamPlus j) p) *
              aux_kernelBracketProduct q j (v.1 - p, v.2 - p)).sum := by
    simpa [P, lamMinus, lamPlus, scratch_caseThreeLambdaMinus,
      scratch_caseThreeLambdaPlus] using hraw
  have hfactor : 0 ≤
      (C_standardBumpPropertiesTilde 0 2 * C_fourScaleGaussianKernel 2) *
        C_hKernelEstimateGaussianDomination :=
    mul_nonneg (mul_nonneg hstd hfour) aux_C_hKernelEstimateGaussianDomination_nonneg
  have hreindex : (P.map S).sum =
      ∑ b ∈ scratch_caseThreeB,
        aux_kernelBracketProduct
          (scratch_caseThreeSlotNat γ i lamMinus lamPlus b) j v := by
    dsimp [P, S]
    exact scratch_caseThree_multiset_slot_sum_reindex γ i lamMinus lamPlus j v
  calc
    |nMultiplier γ hkn ι i j v| ≤
        (C_standardBumpPropertiesTilde 0 2 * C_fourScaleGaussianKernel 2) *
          C_hKernelEstimateGaussianDomination *
          (D * (P.map S).sum) :=
      hraw'.trans (mul_le_mul_of_nonneg_left houter hfactor)
    _ = (C_standardBumpPropertiesTilde 0 2 * C_fourScaleGaussianKernel 2) *
          C_hKernelEstimateGaussianDomination * D * (P.map S).sum := by ring
    _ = (C_standardBumpPropertiesTilde 0 2 * C_fourScaleGaussianKernel 2) *
          C_hKernelEstimateGaussianDomination * D *
          ∑ b ∈ scratch_caseThreeB,
            aux_kernelBracketProduct
              (scratch_caseThreeSlotNat γ i lamMinus lamPlus b) j v := by rw [hreindex]
    _ = _ := by rfl
end Auto.aux_caseThree
