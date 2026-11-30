-- Prove2me | solution 1 for Auto.aux_caseOne_scaledBracketBump_two_sqrt_eq_threeHalves
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:09:35.785329+00:00
-- url     : https://prove2.me/submissions/c2e65f89-9e27-41fd-9427-2cfe04ca5c6d

module
public import Definitions.hex_ca.hex_dc.Def_LeanNct_Auto_MainArgument_MultipliersHLN
public import Definitions.hex_86.hex_94.Def_LeanNct_Auto_Preliminaries_ConvolutionAlongVector
public import Definitions.hex_eb.hex_83.Def_LeanNct_Auto_MainArgument_GaussianDomination

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory
open scoped BigOperators ENNReal Real FourierTransform
noncomputable section
namespace Auto
theorem _root_.solution (t x : ℝ) (ht : 0 < t) :
    Real.rpow (1 + t⁻¹ * |x|) (1 / 2 : ℝ) * scaledBracketBump 2 t x =
      scaledBracketBumpReal (3 / 2 : ℝ) t x := by
  let z : ℝ := 1 + t⁻¹ * |x|
  have hz : 0 < z := by
    dsimp [z]
    positivity
  have habs : |t⁻¹ * x| = t⁻¹ * |x| := by
    rw [abs_mul, abs_inv, abs_of_pos ht]
  have hnegTwo : z⁻¹ ^ (2 : ℕ) = Real.rpow z (-2 : ℝ) := by
    calc
      z⁻¹ ^ (2 : ℕ) = (z ^ (2 : ℕ))⁻¹ := by rw [inv_pow]
      _ = (Real.rpow z (2 : ℝ))⁻¹ := by
        congr 1
        exact (Real.rpow_natCast z 2).symm
      _ = Real.rpow z (-2 : ℝ) := (Real.rpow_neg hz.le 2).symm
  unfold scaledBracketBump scaledBracketBumpReal
  rw [habs]
  change Real.rpow z (1 / 2 : ℝ) * (t⁻¹ * z⁻¹ ^ (2 : ℕ)) =
    t⁻¹ * Real.rpow z (-(3 / 2 : ℝ))
  rw [hnegTwo]
  calc
    Real.rpow z (1 / 2 : ℝ) * (t⁻¹ * Real.rpow z (-2 : ℝ)) =
        t⁻¹ * (Real.rpow z (1 / 2 : ℝ) * Real.rpow z (-2 : ℝ)) := by ring
    _ = t⁻¹ * Real.rpow z ((1 / 2 : ℝ) + (-2 : ℝ)) := by
      have hsum : Real.rpow z ((1 / 2 : ℝ) + (-2 : ℝ)) =
          Real.rpow z (1 / 2 : ℝ) * Real.rpow z (-2 : ℝ) :=
        Real.rpow_add hz _ _
      exact congrArg (fun r : ℝ => t⁻¹ * r) hsum.symm
    _ = t⁻¹ * Real.rpow z (-(3 / 2 : ℝ)) := by ring_nf
end Auto
