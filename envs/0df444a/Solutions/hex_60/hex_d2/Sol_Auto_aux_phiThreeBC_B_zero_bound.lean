-- Prove2me | solution 1 for Auto.aux_phiThreeBC.B_zero_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T20:40:03.023425+00:00
-- url     : https://prove2.me/submissions/8adbb67b-17f6-4017-bcc1-00e7eaba33df

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
open Auto.aux_phiThreeBC
noncomputable section
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal
namespace Auto.aux_phiThreeBC
theorem _root_.solution (b : windowBasedBumpFunctions) (k : ℤ) (x : ℝ) :
    ‖iteratedDeriv 0 (B b k) x‖ ≤ 1 := by
  have hwin : cnWindow C_uniPair N_uniPair b.phi0 := b.universalPair.1
  rcases hwin.2.1 ((2 : ℝ) ^ (-k) * x) with ⟨r, hr, hEq⟩
  rw [iteratedDeriv_zero, show B b k x = r by exact hEq]
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr.1]
  exact hr.2
end Auto.aux_phiThreeBC
