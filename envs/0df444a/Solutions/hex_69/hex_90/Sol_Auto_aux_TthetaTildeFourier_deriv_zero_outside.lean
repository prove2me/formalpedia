-- Prove2me | solution 1 for Auto.aux_TthetaTildeFourier_deriv_zero_outside
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:21:07.683849+00:00
-- url     : https://prove2.me/submissions/3b1ac31d-e02e-4b44-ac8d-d328b0634128

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_37.hex_2d.Thm_Auto_aux_thetaPrimitive_T_tilde_fourier_support
public import Theorems.hex_29.hex_94.Thm_Auto_aux_tsupport_iteratedDeriv_subset


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution
    (b : windowBasedBumpFunctions) (m : ℕ) (xi : ℝ)
    (hxi : xi ∉ aux_frequencyAnnulus) :
    iteratedDeriv m (aux_TthetaTildeFourier b) xi = 0 := by
  have hsupp : Function.support (aux_TthetaTildeFourier b) ⊆
      aux_frequencyAnnulus := by
    simpa [aux_TthetaTildeFourier] using aux_thetaPrimitive_T_tilde_fourier_support b
  have hclosed : IsClosed aux_frequencyAnnulus := by
    unfold aux_frequencyAnnulus
    exact isClosed_Icc.union isClosed_Icc
  have htsupp : tsupport (aux_TthetaTildeFourier b) ⊆
      aux_frequencyAnnulus := closure_minimal hsupp hclosed
  have hderivSupp : Function.support
      (iteratedDeriv m (aux_TthetaTildeFourier b)) ⊆ aux_frequencyAnnulus :=
    (subset_tsupport _).trans
      ((Auto.aux_tsupport_iteratedDeriv_subset
        (aux_TthetaTildeFourier b) m).trans htsupp)
  apply Function.notMem_support.mp
  intro hmem
  exact hxi (hderivSupp hmem)
end Auto
