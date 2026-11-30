-- Prove2me | solution 1 for Auto.aux_mainBumpTwo_phiThree_T_fourier_support_small
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T01:33:52.400956+00:00
-- url     : https://prove2.me/submissions/aa013569-9419-422f-bb27-262c318b6ebc

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_24.hex_a2.Thm_Auto_aux_mainBumpTwo_phiThree_fourier_support_small
public import Theorems.hex_2f.hex_da.Thm_Auto_aux_mainBumpTwo_frequencyAnnulus_closed
public import Theorems.hex_c6.hex_aa.Thm_Auto_aux_mainBumpTwo_phiThree_T_fourier_formula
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
    (b : windowBasedBumpFunctions) (k : ℤ) :
    Function.support (FourierTransform.fourier (fun x : ℝ ↦
      (Auto.aux_sd_T
        (windowBasedBumpFunctions.phiThree b k) x : ℂ))) ⊆ aux_frequencyAnnulus := by
  intro xi hxi
  have hne := Function.mem_support.mp hxi
  have hformula := aux_mainBumpTwo_phiThree_T_fourier_formula b k 0 xi
  simp only [iteratedDeriv_zero, Nat.cast_zero, zero_mul] at hformula
  rw [hformula] at hne
  have hderiv : iteratedDeriv 1
      (FourierTransform.fourier
        (fun x : ℝ ↦ (windowBasedBumpFunctions.phiThree b k x : ℂ))) xi ≠ 0 := by
    intro hzero
    simp [hzero] at hne
  let F : ℝ → ℂ := FourierTransform.fourier
    (fun x : ℝ ↦ (windowBasedBumpFunctions.phiThree b k x : ℂ))
  have hFtsupp : tsupport F ⊆ aux_frequencyAnnulus :=
    closure_minimal (aux_mainBumpTwo_phiThree_fourier_support_small b k)
      aux_mainBumpTwo_frequencyAnnulus_closed
  have hderivSupp : Function.support (iteratedDeriv 1 F) ⊆ aux_frequencyAnnulus :=
    (subset_tsupport _).trans
      ((Auto.aux_tsupport_iteratedDeriv_subset F 1).trans
        hFtsupp)
  apply hderivSupp
  exact Function.mem_support.mpr hderiv
end Auto
