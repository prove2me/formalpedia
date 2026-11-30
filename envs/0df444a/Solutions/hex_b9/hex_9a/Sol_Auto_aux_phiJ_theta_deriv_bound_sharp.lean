-- Prove2me | solution 1 for Auto.aux_phiJ_theta_deriv_bound_sharp
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:23:47.395762+00:00
-- url     : https://prove2.me/submissions/ea6d0992-23eb-4a4b-acdb-2fd30cc103e1

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_90.hex_1e.Def_LeanNct_Auto_Reduction_VariationSeminorms
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_f7.hex_10.Def_LeanNct_Auto_Preliminaries_MKernels
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Theorems.hex_ad.hex_04.Thm_Auto_aux_phiJ_profile_deriv_bound
public import Theorems.hex_f6.hex_44.Thm_Auto_aux_phiJ_theta_deriv_formula

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution (phi0 phi1 : SchwartzMap ℝ ℝ)
    (hpair : uniPair phi0 phi1) (m : ℕ) (hm : m < 3) (xi : ℝ) :
    ‖iteratedDeriv m (aux_phiJ_theta phi0 phi1) xi‖ ≤
      (2 : ℝ) ^ (5 * m + 1) * C_uniPair := by
  have hm3 : m ≤ 3 := by omega
  have h0 : cnWindow C_uniPair N_uniPair phi0 := hpair.1
  have h1 : cnWindow C_uniPair N_uniPair phi1 := hpair.2.1
  have hF0 := aux_phiJ_profile_deriv_bound C_uniPair N_uniPair phi0 h0 m
    (by simpa [N_uniPair] using hm3)
  have hF1 := aux_phiJ_profile_deriv_bound C_uniPair N_uniPair phi1 h1 m
    (by simpa [N_uniPair] using hm3)
  rw [aux_phiJ_theta_deriv_formula]
  calc
    ‖((2 : ℝ) ^ (-5 : ℤ)) ^ m • iteratedDeriv m (aux_phiJ_profile phi0)
          ((2 : ℝ) ^ (-5 : ℤ) * xi) -
        ((2 : ℝ) ^ (5 : ℤ)) ^ m • iteratedDeriv m (aux_phiJ_profile phi1)
          ((2 : ℝ) ^ (5 : ℤ) * xi)‖ ≤
        ‖((2 : ℝ) ^ (-5 : ℤ)) ^ m • iteratedDeriv m (aux_phiJ_profile phi0)
          ((2 : ℝ) ^ (-5 : ℤ) * xi)‖ +
        ‖((2 : ℝ) ^ (5 : ℤ)) ^ m • iteratedDeriv m (aux_phiJ_profile phi1)
          ((2 : ℝ) ^ (5 : ℤ) * xi)‖ := norm_sub_le _ _
    _ = ((2 : ℝ) ^ (-5 : ℤ)) ^ m *
          ‖iteratedDeriv m (aux_phiJ_profile phi0) ((2 : ℝ) ^ (-5 : ℤ) * xi)‖ +
        ((2 : ℝ) ^ (5 : ℤ)) ^ m *
          ‖iteratedDeriv m (aux_phiJ_profile phi1) ((2 : ℝ) ^ (5 : ℤ) * xi)‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (zpow_nonneg (by norm_num) _) _),
        abs_of_nonneg (pow_nonneg (zpow_nonneg (by norm_num) _) _)]
    _ ≤ ((2 : ℝ) ^ (-5 : ℤ)) ^ m * C_uniPair +
        ((2 : ℝ) ^ (5 : ℤ)) ^ m * C_uniPair := by
      apply add_le_add
      · exact mul_le_mul_of_nonneg_left (hF0 _)
          (pow_nonneg (zpow_nonneg (by norm_num) _) _)
      · exact mul_le_mul_of_nonneg_left (hF1 _)
          (pow_nonneg (zpow_nonneg (by norm_num) _) _)
    _ ≤ (2 : ℝ) ^ (5 * m + 1) * C_uniPair := by
      interval_cases m <;> norm_num [C_uniPair]
end Auto
