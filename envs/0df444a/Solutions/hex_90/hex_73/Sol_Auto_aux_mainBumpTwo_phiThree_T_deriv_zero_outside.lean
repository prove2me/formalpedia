-- Prove2me | solution 1 for Auto.aux_mainBumpTwo_phiThree_T_deriv_zero_outside
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:34:51.079502+00:00
-- url     : https://prove2.me/submissions/166e5e5e-661b-4665-afe9-66914d970ad5

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_81.hex_72.Thm_Auto_aux_mainBumpTwo_frequencyAnnulus_subset_Icc
public import Theorems.hex_bd.hex_4d.Thm_Auto_aux_mainBumpTwo_phiThree_T_fourier_support_small
public import Theorems.hex_29.hex_94.Thm_Auto_aux_tsupport_iteratedDeriv_subset


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution
    (b : windowBasedBumpFunctions) (k : ℤ) (m : ℕ) (xi : ℝ)
    (hxi : xi ∉ Set.Icc (-1 : ℝ) 1) :
    iteratedDeriv m
      (FourierTransform.fourier (fun x : ℝ ↦
        (Auto.aux_sd_T
          (windowBasedBumpFunctions.phiThree b k) x : ℂ))) xi = 0 := by
  let F : ℝ → ℂ := FourierTransform.fourier (fun x : ℝ ↦
    (Auto.aux_sd_T
      (windowBasedBumpFunctions.phiThree b k) x : ℂ))
  have hFtsupp : tsupport F ⊆ Set.Icc (-1 : ℝ) 1 :=
    closure_minimal
      ((aux_mainBumpTwo_phiThree_T_fourier_support_small b k).trans
        aux_mainBumpTwo_frequencyAnnulus_subset_Icc)
      isClosed_Icc
  have hderivSupp : Function.support (iteratedDeriv m F) ⊆ Set.Icc (-1 : ℝ) 1 :=
    (subset_tsupport _).trans
      ((Auto.aux_tsupport_iteratedDeriv_subset F m).trans
        hFtsupp)
  change iteratedDeriv m F xi = 0
  apply Function.notMem_support.mp
  intro hsupp
  exact hxi (hderivSupp hsupp)
end Auto
