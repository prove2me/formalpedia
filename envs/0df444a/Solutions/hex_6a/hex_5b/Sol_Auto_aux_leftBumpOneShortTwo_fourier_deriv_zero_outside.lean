-- Prove2me | solution 1 for Auto.aux_leftBumpOneShortTwo_fourier_deriv_zero_outside
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:41:11.417739+00:00
-- url     : https://prove2.me/submissions/b00a9997-e258-421b-8732-03745cd09d0d

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_29.hex_94.Thm_Auto_aux_tsupport_iteratedDeriv_subset
public import Theorems.hex_52.hex_83.Thm_Auto_thetaTildeFourier_support


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions)
    (m : ℕ) (xi : ℝ) (hxi : xi ∉ aux_frequencyAnnulus) :
    iteratedDeriv m (aux_leftBumpOneShortTwo_fourier b) xi = 0 := by
  have hsupp : Function.support (aux_leftBumpOneShortTwo_fourier b) ⊆ aux_frequencyAnnulus := by
    simpa [aux_leftBumpOneShortTwo_fourier] using thetaTildeFourier_support b
  have hclosed : IsClosed aux_frequencyAnnulus := by
    unfold aux_frequencyAnnulus
    exact isClosed_Icc.union isClosed_Icc
  have htsupp : tsupport (aux_leftBumpOneShortTwo_fourier b) ⊆ aux_frequencyAnnulus :=
    closure_minimal hsupp hclosed
  have hderivSupp : Function.support
      (iteratedDeriv m (aux_leftBumpOneShortTwo_fourier b)) ⊆ aux_frequencyAnnulus :=
    (subset_tsupport _).trans
      ((aux_tsupport_iteratedDeriv_subset (aux_leftBumpOneShortTwo_fourier b) m).trans htsupp)
  apply Function.notMem_support.mp
  intro hmem
  exact hxi (hderivSupp hmem)
end Auto
