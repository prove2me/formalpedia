-- Prove2me | solution 2 for Auto.fourScale_rpow_sqrt_cancel
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:59:24.822513+00:00
-- url     : https://prove2.me/submissions/b5d41a3c-22f3-4ad4-88b6-926744356eea

module
public import Definitions.hex_29.hex_ec.Def_LeanNct_Auto_Reduction_OnDiagonalMainArgument
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Theorems.hex_14.hex_93.Thm_Auto_rpow_neg_half_mul_sqrt

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real Convolution RealInnerProductSpace
noncomputable section
namespace Auto
theorem _root_.solution (c : ℂ) (g : ℝ)
    (hg : 0 ≤ g) (hzero : g = 0 → c = 0) :
    (c * ((g ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) * (Real.sqrt g : ℂ) = c := by
  by_cases hgzero : g = 0
  · rw [hzero hgzero]
    simp
  · have hgpos : 0 < g := lt_of_le_of_ne hg (Ne.symm hgzero)
    have hscalar : g ^ (-(1 / 2 : ℝ)) * Real.sqrt g = 1 :=
      rpow_neg_half_mul_sqrt g hgpos
    have hscalarC : ((g ^ (-(1 / 2 : ℝ)) * Real.sqrt g : ℝ) : ℂ) = 1 := by
      exact_mod_cast hscalar
    calc
      (c * ((g ^ (-(1 / 2 : ℝ)) : ℝ) : ℂ)) * (Real.sqrt g : ℂ) =
          c * ((g ^ (-(1 / 2 : ℝ)) * Real.sqrt g : ℝ) : ℂ) := by
            push_cast
            ring
      _ = c := by rw [hscalarC, mul_one]
end Auto
