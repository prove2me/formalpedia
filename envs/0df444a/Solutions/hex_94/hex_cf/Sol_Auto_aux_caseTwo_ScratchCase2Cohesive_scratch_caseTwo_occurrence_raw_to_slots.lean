-- Prove2me | solution 1 for Auto.aux_caseTwo.ScratchCase2Cohesive.scratch_caseTwo_occurrence_raw_to_slots
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:08:23.992968+00:00
-- url     : https://prove2.me/submissions/907313cb-0b40-47a2-b3c4-b9a2b83075e2

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_f0.hex_72.Thm_Auto_aux_caseTwo_ScratchCase2Fourier_scratch_caseTwo_u0_occurrence
public import Theorems.hex_54.hex_23.Thm_Auto_aux_caseTwo_scratch_caseTwo_u0_primitive_kernelBracket
public import Theorems.hex_aa.hex_9f.Thm_Auto_aux_caseTwo_scratch_negative_distanceBall_sqrt_scale_le
public import Theorems.hex_a2.hex_c8.Thm_Auto_aux_caseTwo_scratch_caseTwo_u1_primitive_occurrence
public import Theorems.hex_cf.hex_f8.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwoLambda_spaced
public import Theorems.hex_9a.hex_63.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwoPrimitive_bound
public import Theorems.hex_a9.hex_a1.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_ratio_of_package
public import Theorems.hex_0d.hex_60.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_weighted_kernel_integrable
public import Theorems.hex_89.hex_fd.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwoSlotTerm_nonneg
public import Theorems.hex_ae.hex_d6.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_u0_bound_to_slots
public import Theorems.hex_f1.hex_8d.Thm_Auto_aux_caseTwo_ScratchCase2Cohesive_scratch_caseTwo_u1_bound_to_slots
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
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hnegative : ι.1.1 < 0)
    (P : Multiset (SequencePair × Fin 2)) (hP : aux_HKernelDerivativeGaussianBound γ i P)
    (q : SequencePair × Fin 2) (hqmem : q ∈ P) (w0 w1 : ℝ) :
    (∫ p : ℝ, |scratch_caseTwoPrimitive γ hkn ι i j p| *
      (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
        aux_kernelBracketProduct q j (w0 - w1 - p, w0 + w1 - p))) ≤
      9 * ((3 / 2 : ℝ) * C_standardBumpPropertiesTilde 0 3 *
        C_fourScaleGaussianKernel 3) * (2 : ℝ) ^ (ι.1.1 + 1) *
        C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 *
        ∑ r : Fin 5, scratch_caseTwoSlotTerm (scratch_caseTwoLambda γ ι i) q j
          (w0 - w1, w0 + w1) r := by
  let lamSeq : ℤ → ℝ := scratch_caseTwoLambda γ ι i
  let lam : ℝ := lamSeq j
  let A : ℝ := (3 / 2 : ℝ) * C_standardBumpPropertiesTilde 0 3 *
    C_fourScaleGaussianKernel 3
  let r : ℝ := (2 : ℝ) ^ (ι.1.1 + 1)
  let R : ℝ → ℝ := scratch_caseTwoPrimitive γ hkn ι i j
  let v : RealPlane := (w0 - w1, w0 + w1)
  rcases hP.1 q hqmem with ⟨hqball0, hqball1⟩
  have hq : ∀ s : Fin 2, SpacedSequence (q.1 s) := by
    intro s
    fin_cases s
    · exact hqball0.1
    · exact hqball1.1
  have hlamSeq : SpacedSequence lamSeq := by
    simpa [lamSeq] using scratch_caseTwoLambda_spaced γ ι i
  have hlam : 0 < lam := by
    dsimp [lam, lamSeq, scratch_caseTwoLambda]
    exact mul_pos (zpow_pos (by norm_num) _) ((γ.scales_spaced i 1) _).1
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
  have hr : 0 ≤ r := by
    dsimp [r]
    positivity
  have hratio : lam * ((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) ≤ r := by
    simpa [lam, lamSeq, r] using
      scratch_caseTwo_ratio_of_package γ ι i j hnegative P hP q hqmem
  have hR (p : ℝ) : |R p| ≤ A * lam * scaledBracketBump 2 lam p := by
    simpa [R, A, lam, lamSeq] using
      scratch_caseTwoPrimitive_bound γ hkn ι i j hnegative p
  have hint : Integrable (fun p : ℝ => scaledBracketBump 2 lam p *
      aux_kernelBracketProduct q j (w0 - w1 - p, w0 + w1 - p)) :=
    scratch_caseTwo_weighted_kernel_integrable q j w0 w1 lam (hq 0) (hq 1) hlam
  have hintκ : Integrable (fun p : ℝ => scaledBracketBump 2 lam p *
      (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
        aux_kernelBracketProduct q j (w0 - w1 - p, w0 + w1 - p))) := by
    convert hint.const_mul ((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) using 1
    funext p
    ring
  by_cases hqu : q.2 = 0
  · have hscalar := ScratchCase2Fourier.scratch_caseTwo_u0_occurrence
      v.1 v.2 lam (q.1 0 j) (q.1 1 j) hlam ((hq 0 j).1) ((hq 1 j).1)
    have hraw := scratch_caseTwo_u0_primitive_kernelBracket q j v lam A r R hqu
      (hq 0) (hq 1) hlam hA hr hratio hR (by
        simpa [v, mul_assoc] using hintκ) (by simpa [v] using hscalar)
    have hslots := scratch_caseTwo_u0_bound_to_slots lamSeq hlamSeq q hq j v hqu
      _ A r hA hr (by simpa [lam, lamSeq, R, v] using hraw)
    simpa [lamSeq, A, r, v] using hslots
  · have hqu1 : q.2 = 1 := Fin.eq_one_of_ne_zero q.2 hqu
    have hscale : Real.sqrt 2 * lam ≤ q.1 0 j := by
      dsimp [lam, lamSeq, scratch_caseTwoLambda]
      exact scratch_negative_distanceBall_sqrt_scale_le (γ.scales_spaced i 1) hqball0
        ι.1.1 hnegative j
    have hraw := scratch_caseTwo_u1_primitive_occurrence q j w0 w1 lam A r R hqu1
      (hq 0) (hq 1) hlam hA hr hscale hratio hR hint
    have hK : 0 ≤ 4 * A * r * C_twoBumpEstimate 2 2 := by
      have htwo : 0 ≤ C_twoBumpEstimate 2 2 := by norm_num [C_twoBumpEstimate]
      positivity
    have hslots := scratch_caseTwo_u1_bound_to_slots lamSeq hlamSeq q hq j v hqu1
      _ (4 * A * r * C_twoBumpEstimate 2 2) hK (by simpa [v, R, mul_assoc] using hraw)
    have hsum : 0 ≤ ∑ s : Fin 5, scratch_caseTwoSlotTerm lamSeq q j v s := by
      apply Finset.sum_nonneg
      intro s _
      exact scratch_caseTwoSlotTerm_nonneg lamSeq hlamSeq q hq j v s
    have htri : C_bumpTriangle 1 1 2 2 = 4 := by
      norm_num [C_bumpTriangle, C_bumpTriangleTilde, Real.rpow_natCast]
    have hcoef : 4 * A * r * C_twoBumpEstimate 2 2 ≤
        9 * A * r * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2 := by
      rw [htri]
      nlinarith [mul_nonneg hA hr,
        (show 0 ≤ C_twoBumpEstimate 2 2 by norm_num [C_twoBumpEstimate])]
    calc
      (∫ p : ℝ, |scratch_caseTwoPrimitive γ hkn ι i j p| *
          (((q.1 0 j)⁻¹ + (q.1 1 j)⁻¹) *
            aux_kernelBracketProduct q j (w0 - w1 - p, w0 + w1 - p))) ≤
          (4 * A * r * C_twoBumpEstimate 2 2) *
            ∑ s : Fin 5, scratch_caseTwoSlotTerm lamSeq q j v s := by
        simpa [R, v, mul_assoc] using hslots
      _ ≤ (9 * A * r * C_bumpTriangle 1 1 2 2 * C_twoBumpEstimate 2 2) *
            ∑ s : Fin 5, scratch_caseTwoSlotTerm lamSeq q j v s :=
        mul_le_mul_of_nonneg_right hcoef hsum
      _ = _ := by rfl
end Auto.aux_caseTwo.ScratchCase2Cohesive
