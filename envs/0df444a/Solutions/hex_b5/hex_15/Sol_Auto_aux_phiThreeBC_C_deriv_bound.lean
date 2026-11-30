-- Prove2me | solution 1 for Auto.aux_phiThreeBC.C_deriv_bound
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T09:59:13.011053+00:00
-- url     : https://prove2.me/submissions/7b68b72a-1034-4c62-91dc-a4e792d7e676

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_3b.hex_d8.Thm_Auto_aux_phiThreeBC_F_contDiff
public import Theorems.hex_90.hex_d3.Thm_Auto_aux_phiThreeBC_F_deriv_bound
public import Theorems.hex_7e.hex_09.Thm_Auto_aux_phiThreeBC_C_eq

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
theorem _root_.solution (b : windowBasedBumpFunctions) (m : ℕ)
    (hm : m ≤ 3) (x : ℝ) :
    ‖iteratedDeriv m (C b) x‖ ≤ (1 + (2:ℝ)^m) * C_uniPair := by
  rw [C_eq]
  change ‖iteratedDeriv m ((F b) - (fun x : ℝ => F b (2*x))) x‖ ≤ _
  have hF : ContDiff ℝ m (F b) :=
    (F_contDiff b).of_le (show (m : WithTop ℕ∞) ≤ 3 by exact_mod_cast hm)
  have hcomp : ContDiff ℝ m (fun x : ℝ => F b (2*x)) :=
    hF.comp (contDiff_const.mul contDiff_id)
  rw [iteratedDeriv_sub hF.contDiffAt hcomp.contDiffAt,
    congrFun (iteratedDeriv_comp_const_smul hF 2) x]
  have h1 := F_deriv_bound b m hm x
  have h2 := F_deriv_bound b m hm (2*x)
  calc
    ‖iteratedDeriv m (F b) x - (2:ℝ) ^ m • iteratedDeriv m (F b) (2 * x)‖ ≤
        ‖iteratedDeriv m (F b) x‖ + ‖(2:ℝ) ^ m • iteratedDeriv m (F b) (2 * x)‖ :=
      norm_sub_le _ _
    _ = ‖iteratedDeriv m (F b) x‖ + (2:ℝ)^m * ‖iteratedDeriv m (F b) (2 * x)‖ := by
      rw [norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg (by norm_num) _)]
    _ ≤
        C_uniPair + (2:ℝ)^m * C_uniPair := by gcongr
    _ = (1 + (2:ℝ)^m) * C_uniPair := by ring
end Auto.aux_phiThreeBC
