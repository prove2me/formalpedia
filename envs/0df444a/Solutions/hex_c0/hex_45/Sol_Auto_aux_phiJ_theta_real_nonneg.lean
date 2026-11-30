-- Prove2me | solution 1 for Auto.aux_phiJ_theta_real_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T10:28:35.563305+00:00
-- url     : https://prove2.me/submissions/c80ed0d8-36ba-48f2-9bfc-103071c82347

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_01.hex_15.Thm_Auto_aux_phiJ_profile_eq_one_of_abs_le_half
public import Theorems.hex_c1.hex_14.Thm_Auto_aux_phiJ_profile_eq_zero_of_one_lt_abs
public import Theorems.hex_25.hex_a3.Thm_Auto_aux_phiJ_theta_eq_zero_small
public import Theorems.hex_33.hex_c5.Thm_Auto_aux_phiJ_theta_eq_zero_large

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1) (xi : ℝ) :
    ∃ r : ℝ, 0 ≤ r ∧ aux_phiJ_theta phi0 phi1 xi = r := by
  have h0 : cnWindow C_uniPair N_uniPair phi0 := hpair.1
  have h1 : cnWindow C_uniPair N_uniPair phi1 := hpair.2.1
  by_cases hsmall : |xi| ≤ 1 / 64
  · refine ⟨0, le_rfl, ?_⟩
    simpa using aux_phiJ_theta_eq_zero_small phi0 phi1 hpair xi hsmall
  have hsmall' : 1 / 64 < |xi| := lt_of_not_ge hsmall
  by_cases hmid : |xi| ≤ 16
  · rcases h1.2.1 ((2 : ℝ) ^ (5 : ℤ) * xi) with ⟨r, hr, hEq⟩
    have hEq' : aux_phiJ_profile phi1 ((2 : ℝ) ^ (5 : ℤ) * xi) = r := by
      simpa [aux_phiJ_profile] using hEq
    refine ⟨1 - r, sub_nonneg.mpr hr.2, ?_⟩
    have hleft : |(2 : ℝ) ^ (-5 : ℤ) * xi| ≤ 1 / 2 := by
      rw [abs_mul, abs_of_pos (zpow_pos (by norm_num) _)]
      norm_num
      linarith
    unfold aux_phiJ_theta
    rw [aux_phiJ_profile_eq_one_of_abs_le_half phi0 h0 _ hleft, hEq']
    push_cast
    ring
  have hmid' : 16 < |xi| := lt_of_not_ge hmid
  by_cases hlarge : |xi| ≤ 64
  · rcases h0.2.1 ((2 : ℝ) ^ (-5 : ℤ) * xi) with ⟨r, hr, hEq⟩
    have hEq' : aux_phiJ_profile phi0 ((2 : ℝ) ^ (-5 : ℤ) * xi) = r := by
      simpa [aux_phiJ_profile] using hEq
    refine ⟨r, hr.1, ?_⟩
    have hright : 1 < |(2 : ℝ) ^ (5 : ℤ) * xi| := by
      rw [abs_mul, abs_of_pos (zpow_pos (by norm_num) _)]
      norm_num
      linarith
    unfold aux_phiJ_theta
    rw [hEq', aux_phiJ_profile_eq_zero_of_one_lt_abs phi1 h1 _ hright]
    ring
  · refine ⟨0, le_rfl, ?_⟩
    have hlarge' : 64 < |xi| := lt_of_not_ge hlarge
    simpa using aux_phiJ_theta_eq_zero_large phi0 phi1 hpair xi hlarge'
end Auto
