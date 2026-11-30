-- Prove2me | solution 1 for Auto.aux_phiJ_profile_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:24:46.167625+00:00
-- url     : https://prove2.me/submissions/0d466e63-9253-4f40-b9c5-8dd70b34e167

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_29.hex_94.Thm_Auto_aux_tsupport_iteratedDeriv_subset


set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (c : ℝ) (N : ℕ)
    (phi : SchwartzMap ℝ ℝ) (hwin : cnWindow c N phi)
    (m : ℕ) (hm : m ≤ N) (xi : ℝ) :
    ‖iteratedDeriv m (aux_phiJ_profile phi) xi‖ ≤ c := by
  have hFsupp : Function.support (aux_phiJ_profile phi) ⊆ Set.Icc (-1 : ℝ) 1 := by
    simpa [aux_phiJ_profile] using hwin.2.2.1
  have hFtsupp : tsupport (aux_phiJ_profile phi) ⊆ Set.Icc (-1 : ℝ) 1 :=
    closure_minimal hFsupp isClosed_Icc
  by_cases hxi : xi ∈ Set.Icc (-1 : ℝ) 1
  · change ‖iteratedDeriv m (fun x : ℝ =>
        FourierTransform.fourier (fun y : ℝ => (phi y : ℂ)) x) xi‖ ≤ c
    exact hwin.2.2.2.2 xi hxi m hm
  · have hderivSupp : Function.support (iteratedDeriv m (aux_phiJ_profile phi)) ⊆
        Set.Icc (-1 : ℝ) 1 :=
      (subset_tsupport _).trans
        ((Auto.aux_tsupport_iteratedDeriv_subset
          (aux_phiJ_profile phi) m).trans hFtsupp)
    have hzero : iteratedDeriv m (aux_phiJ_profile phi) xi = 0 := by
      apply Function.notMem_support.mp
      intro hsupp
      exact hxi (hderivSupp hsupp)
    rw [hzero, norm_zero]
    exact hwin.1.le
end Auto
