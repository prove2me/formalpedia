-- Prove2me | solution 1 for Auto.lMultiplier_memDoubleSequence
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T19:05:35.307744+00:00
-- url     : https://prove2.me/submissions/1d3d81c9-02ae-4b2b-b101-09868876bbd2

module
public import Definitions.hex_d9.hex_b0.Def_LeanNct_Auto_MainArgument_SandwichKernel
public import Definitions.hex_ee.hex_a3.Def_LeanNct_Auto_Preliminaries_BumpsAndEstimates
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Theorems.hex_4a.hex_bf.Thm_Auto_hMultiplier_memDoubleSequence
public import Theorems.hex_f4.hex_85.Thm_Auto_aux_standardBumpRescale_memW0
public import Theorems.hex_17.hex_a7.Thm_Auto_aux_memW0_convolutionAlong
public import Theorems.hex_93.hex_6d.Thm_Auto_aux_memW0_sub
public import Theorems.hex_ba.hex_4c.Thm_Auto_aux_spacedSequence_pos


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Topology Metric
open scoped BigOperators ENNReal Real FourierTransform RealInnerProductSpace Convolution
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (γ : GeometricParameters n)
    (ι : MultiplierIndex γ) : MemDoubleSequence γ.k (lMultiplier γ ι) := by
  intro i j
  unfold lMultiplier
  split_ifs with hzero hpositive
  · have hphi : MemW0 (fun p : ℝ =>
        standardBumpRescale (γ.scales i 1 (j + ι.1.2 - 1)) p -
          standardBumpRescale (γ.scales i 1 (j + ι.1.2)) p) :=
      Auto.aux_memW0_sub
        (aux_standardBumpRescale_memW0
          (aux_spacedSequence_pos (γ.scales_spaced i 1) _))
        (aux_standardBumpRescale_memW0
          (aux_spacedSequence_pos (γ.scales_spaced i 1) _))
    have hconv := Auto.aux_memW0_convolutionAlong
      (hMultiplier γ i j) (hMultiplier_memDoubleSequence γ i j) _ hphi (1, 1)
    convert hconv using 1
    funext v
    rcases v with ⟨v₁, v₂⟩
    simp [smul_eq_mul, sub_eq_add_neg]
  · have hphi : MemW0 (fun p : ℝ =>
        standardBumpRescale ((2 : ℝ) ^ (ι.1.1 - 1) *
          γ.scales i 1 (j + (geometricDelta γ : ℤ))) p -
          standardBumpRescale ((2 : ℝ) ^ ι.1.1 *
            γ.scales i 1 (j + (geometricDelta γ : ℤ))) p) :=
      Auto.aux_memW0_sub
        (aux_standardBumpRescale_memW0
          (mul_pos (zpow_pos (by norm_num) _)
            (aux_spacedSequence_pos (γ.scales_spaced i 1) _)))
        (aux_standardBumpRescale_memW0
          (mul_pos (zpow_pos (by norm_num) _)
            (aux_spacedSequence_pos (γ.scales_spaced i 1) _)))
    have hconv := Auto.aux_memW0_convolutionAlong
      (hMultiplier γ i j) (hMultiplier_memDoubleSequence γ i j) _ hphi (1, 1)
    convert hconv using 1
    funext v
    rcases v with ⟨v₁, v₂⟩
    simp [smul_eq_mul, sub_eq_add_neg]
  · have hphi : MemW0 (fun p : ℝ =>
        standardBumpRescale ((2 : ℝ) ^ ι.1.1 *
          γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) p -
          standardBumpRescale ((2 : ℝ) ^ (ι.1.1 + 1) *
            γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)) p) :=
      Auto.aux_memW0_sub
        (aux_standardBumpRescale_memW0
          (mul_pos (zpow_pos (by norm_num) _)
            (aux_spacedSequence_pos (γ.scales_spaced i 1) _)))
        (aux_standardBumpRescale_memW0
          (mul_pos (zpow_pos (by norm_num) _)
            (aux_spacedSequence_pos (γ.scales_spaced i 1) _)))
    have hconv := Auto.aux_memW0_convolutionAlong
      (hMultiplier γ i j) (hMultiplier_memDoubleSequence γ i j) _ hphi (1, 1)
    convert hconv using 1
    funext v
    rcases v with ⟨v₁, v₂⟩
    simp [smul_eq_mul, sub_eq_add_neg]
end Auto
