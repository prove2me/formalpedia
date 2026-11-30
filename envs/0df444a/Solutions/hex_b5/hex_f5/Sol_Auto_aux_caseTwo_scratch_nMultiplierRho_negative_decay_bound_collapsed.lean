-- Prove2me | solution 1 for Auto.aux_caseTwo.scratch_nMultiplierRho_negative_decay_bound_collapsed
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T23:04:50.637419+00:00
-- url     : https://prove2.me/submissions/44cae339-b14b-4bdb-a8e9-30a48c6bc299

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination
public import Theorems.hex_48.hex_e3.Thm_Auto_aux_caseTwo_scratch_nMultiplierRho_negative_decay_bound
public import Theorems.hex_bd.hex_58.Thm_Auto_aux_C_gaussianBumpEstimate_nonneg
public import Theorems.hex_0a.hex_02.Thm_Auto_aux_C_secondGaussianEstimate_nonneg
public import Theorems.hex_17.hex_d7.Thm_Auto_aux_scaledBracketBump_scale_le


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
open Filter Topology Metric
open Auto.aux_caseTwo
namespace Auto.aux_caseTwo
theorem _root_.solution {n : ℕ}
    (γ : GeometricParameters n) (hkn : γ.k ≤ n - 1) (ι : MultiplierIndex γ)
    (i : Fin γ.k) (j : ℤ) (hzero : ι.1.1 ≠ 0) (hnegative : ι.1.1 < 0)
    (x : ℝ) :
    |nMultiplierRho γ hkn ι i j x| ≤
      3 * C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3 *
        scaledBracketBump 3
          ((2 : ℝ) ^ (ι.1.1 + 1) * γ.scales i 1
            (j - (geometricDelta γ : ℤ) - 1)) x := by
  let lamMinus : ℝ := (2 : ℝ) ^ ι.1.1 *
    γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)
  let lamPlus : ℝ := (2 : ℝ) ^ (ι.1.1 + 1) *
    γ.scales i 1 (j - (geometricDelta γ : ℤ) - 1)
  have hminus : 0 < lamMinus := by
    dsimp [lamMinus]
    exact mul_pos (zpow_pos (by norm_num) _) ((γ.scales_spaced i 1) _).1
  have hplus : 0 < lamPlus := by
    dsimp [lamPlus]
    exact mul_pos (zpow_pos (by norm_num) _) ((γ.scales_spaced i 1) _).1
  have hhalf : lamPlus = 2 * lamMinus := by
    dsimp [lamMinus, lamPlus]
    rw [zpow_add₀ (by norm_num), zpow_one]
    ring
  have hsmall : scaledBracketBump 3 lamMinus x ≤ 2 * scaledBracketBump 3 lamPlus x := by
    apply aux_scaledBracketBump_scale_le 3 hminus hplus
    · rw [hhalf]
      linarith
    · norm_num
    · rw [hhalf]
  have hsum : scaledBracketBump 3 lamMinus x + scaledBracketBump 3 lamPlus x ≤
      3 * scaledBracketBump 3 lamPlus x := by
    calc
      scaledBracketBump 3 lamMinus x + scaledBracketBump 3 lamPlus x ≤
          2 * scaledBracketBump 3 lamPlus x + scaledBracketBump 3 lamPlus x :=
        add_le_add hsmall le_rfl
      _ = 3 * scaledBracketBump 3 lamPlus x := by ring
  have hC : 0 ≤ C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3 := by
    have hK : 0 ≤ C_fourScaleGaussianKernel 3 := by
      unfold C_fourScaleGaussianKernel
      apply add_nonneg
      · exact mul_nonneg (by unfold C_smoothDecay2; positivity)
          ((aux_C_gaussianBumpEstimate_nonneg 0).trans (le_max_left _ _))
      · exact mul_nonneg (by positivity)
          ((aux_C_secondGaussianEstimate_nonneg 0).trans (le_max_left _ _))
    exact mul_nonneg (by unfold C_standardBumpPropertiesTilde; positivity) hK
  have hraw := scratch_nMultiplierRho_negative_decay_bound γ hkn ι i j hzero hnegative x
  change |nMultiplierRho γ hkn ι i j x| ≤
    3 * C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3 *
      scaledBracketBump 3 lamPlus x
  calc
    |nMultiplierRho γ hkn ι i j x| ≤
        (C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3) *
          (scaledBracketBump 3 lamMinus x + scaledBracketBump 3 lamPlus x) := by
      simpa [lamMinus, lamPlus, mul_assoc] using hraw
    _ ≤ (C_standardBumpPropertiesTilde 0 3 * C_fourScaleGaussianKernel 3) *
        (3 * scaledBracketBump 3 lamPlus x) :=
      mul_le_mul_of_nonneg_left hsum hC
    _ = _ := by ring
end Auto.aux_caseTwo
