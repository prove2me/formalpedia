-- Prove2me | solution 1 for Auto.aux_leftBumpOne_conv_Ici_zero_rescaled_theta_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:50:38.370176+00:00
-- url     : https://prove2.me/submissions/864a2ac6-cb36-4922-857c-1852afa0c322

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions)
    (a x : ℝ) (ha : 0 < a) :
    Auto.aux_realConvolution
      (Auto.aux_indicator (Set.Ici 0))
      (Auto.aux_realRescaled a
        (windowBasedBumpFunctions.theta b)) x =
      a * aux_oneRescaled a (windowBasedBumpFunctions.thetaTilde b) x := by
  let g : ℝ → ℝ := fun z =>
    Auto.aux_indicator (Set.Ici 0) z *
      windowBasedBumpFunctions.theta b (a⁻¹ * x - z)
  have hind (y : ℝ) :
      Auto.aux_indicator (Set.Ici 0) (a⁻¹ * y) =
        Auto.aux_indicator (Set.Ici 0) y := by
    have hmem : a⁻¹ * y ∈ Set.Ici (0 : ℝ) ↔ y ∈ Set.Ici (0 : ℝ) := by
      change 0 ≤ a⁻¹ * y ↔ 0 ≤ y
      exact mul_nonneg_iff_of_pos_left (inv_pos.mpr ha)
    unfold Auto.aux_indicator
    by_cases hy : y ∈ Set.Ici (0 : ℝ)
    · have hy' : a⁻¹ * y ∈ Set.Ici (0 : ℝ) := hmem.mpr hy
      simp [hy, hy']
    · have hy' : a⁻¹ * y ∉ Set.Ici (0 : ℝ) := fun h => hy (hmem.mp h)
      simp [hy, hy']
  have hleft :
      (∫ y : ℝ, Auto.aux_indicator (Set.Ici 0) y *
        Auto.aux_realRescaled a
          (windowBasedBumpFunctions.theta b) (x - y)) =
        a⁻¹ * ∫ y : ℝ, g (a⁻¹ * y) := by
    calc
      (∫ y : ℝ, Auto.aux_indicator (Set.Ici 0) y *
          Auto.aux_realRescaled a
            (windowBasedBumpFunctions.theta b) (x - y)) =
          ∫ y : ℝ, a⁻¹ * g (a⁻¹ * y) := by
            apply integral_congr_ae
            filter_upwards [] with y
            dsimp [g, Auto.aux_realRescaled]
            rw [hind]
            ring_nf
      _ = a⁻¹ * ∫ y : ℝ, g (a⁻¹ * y) := by
        rw [integral_const_mul]
  have hchange := Measure.integral_comp_inv_mul_left g a
  rw [abs_of_pos ha, smul_eq_mul] at hchange
  change (∫ y : ℝ,
      Auto.aux_indicator (Set.Ici 0) y *
      Auto.aux_realRescaled a
        (windowBasedBumpFunctions.theta b) (x - y)) =
    a * (a⁻¹ * ∫ y : ℝ,
      Auto.aux_indicator (Set.Ici 0) y *
        windowBasedBumpFunctions.theta b (a⁻¹ * x - y))
  calc
    (∫ y : ℝ, Auto.aux_indicator (Set.Ici 0) y *
        Auto.aux_realRescaled a
          (windowBasedBumpFunctions.theta b) (x - y)) =
        a⁻¹ * ∫ y : ℝ, g (a⁻¹ * y) := hleft
    _ = a⁻¹ * (a * ∫ y : ℝ, g y) := by rw [hchange]
    _ = ∫ y : ℝ, g y := by field_simp [ha.ne']
    _ = a * (a⁻¹ * ∫ y : ℝ,
        Auto.aux_indicator (Set.Ici 0) y *
          windowBasedBumpFunctions.theta b (a⁻¹ * x - y)) := by
          dsimp [g]
          field_simp [ha.ne']
end Auto
