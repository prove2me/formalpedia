-- Prove2me | solution 1 for Auto.aux_mainBumpOneLongOne_window_profile_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T00:03:59.11572+00:00
-- url     : https://prove2.me/submissions/9e924114-317f-42a1-b815-de6e780b1809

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


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (c : ℝ) (N : ℕ)
    (phi : SchwartzMap ℝ ℝ) (hwin : cnWindow c N phi)
    (m : ℕ) (hm : m ≤ N) (xi : ℝ) :
    ‖iteratedDeriv m
      (FourierTransform.fourier (fun x : ℝ => (phi x : ℂ))) xi‖ ≤ c := by
  let F : ℝ → ℂ := FourierTransform.fourier (fun x : ℝ => (phi x : ℂ))
  have hFsupp : Function.support F ⊆ Set.Icc (-1 : ℝ) 1 := by
    simpa [F] using hwin.2.2.1
  have hFtsupp : tsupport F ⊆ Set.Icc (-1 : ℝ) 1 :=
    closure_minimal hFsupp isClosed_Icc
  by_cases hxi : xi ∈ Set.Icc (-1 : ℝ) 1
  · change ‖iteratedDeriv m F xi‖ ≤ c
    exact hwin.2.2.2.2 xi hxi m hm
  · have hderivSupp : Function.support (iteratedDeriv m F) ⊆
        Set.Icc (-1 : ℝ) 1 :=
      (subset_tsupport _).trans
        ((Auto.aux_tsupport_iteratedDeriv_subset F m).trans
          hFtsupp)
    have hzero : iteratedDeriv m F xi = 0 := by
      apply Function.notMem_support.mp
      intro hsupp
      exact hxi (hderivSupp hsupp)
    rw [hzero, norm_zero]
    exact hwin.1.le
end Auto
