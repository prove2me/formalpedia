-- Prove2me | solution 1 for Auto.aux_phi0_integral_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T18:00:33.009465+00:00
-- url     : https://prove2.me/submissions/124dd13a-20bd-4356-80a3-40a78f5898ab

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
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) :
    ∫ x : ℝ, b.phi0 x = 1 := by
  have hwindow : cnWindow C_uniPair N_uniPair b.phi0 := b.universalPair.1
  have hfourier := hwindow.2.2.2.1 0 (by constructor <;> norm_num)
  rw [Real.fourier_real_eq_integral_exp_smul] at hfourier
  have hcomplex : (∫ x : ℝ, (b.phi0 x : ℂ)) = 1 := by
    simpa using hfourier
  exact_mod_cast hcomplex
end Auto
