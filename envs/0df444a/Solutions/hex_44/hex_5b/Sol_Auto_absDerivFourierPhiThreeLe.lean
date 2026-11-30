-- Prove2me | solution 1 for Auto.absDerivFourierPhiThreeLe
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T20:15:06.928134+00:00
-- url     : https://prove2.me/submissions/9d67c859-e4ea-47c3-8e10-3f67a61362a7

module
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Mathlib.MeasureTheory.Function.LpSpace.DomAct.Continuous
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Theorems.hex_00.hex_5e.Thm_Auto_aux_phiThree_factorA_contDiff
public import Theorems.hex_db.hex_6a.Thm_Auto_aux_phiThree_factorA_deriv_one_le
public import Theorems.hex_45.hex_63.Thm_Auto_aux_phiThree_factorA_deriv_two_le
public import Theorems.hex_c6.hex_13.Thm_Auto_aux_phiThree_factorA_deriv_three_le
public import Theorems.hex_bd.hex_69.Thm_Auto_aux_phiThree_factorA_deriv_zero_le
public import Theorems.hex_a2.hex_a6.Thm_Auto_aux_phiThreeBC_B_contDiff
public import Theorems.hex_60.hex_d2.Thm_Auto_aux_phiThreeBC_B_zero_bound
public import Theorems.hex_9e.hex_8e.Thm_Auto_aux_phiThreeBC_B_deriv_bound
public import Theorems.hex_fe.hex_aa.Thm_Auto_aux_phiThreeBC_C_contDiff
public import Theorems.hex_37.hex_18.Thm_Auto_aux_phiThreeBC_C_zero_bound
public import Theorems.hex_b5.hex_15.Thm_Auto_aux_phiThreeBC_C_deriv_bound
public import Theorems.hex_bd.hex_ac.Thm_Auto_aux_phiThreeProduct_triple_profile_bound
public import Theorems.hex_c0.hex_1c.Thm_Auto_aux_phiThreeSmall_B_mul_C_zero

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Filter Set
open scoped BigOperators FourierTransform Real ENNReal DomAddAct Convolution
noncomputable section
namespace Auto
theorem _root_.solution (b : windowBasedBumpFunctions) (m : ℕ)
    (hm : m < 4) (k : ℤ) (ξ : ℝ) (hξ : |ξ| ≤ 1) :
    ‖iteratedDeriv m
      (FourierTransform.fourier
        (fun x : ℝ ↦ (windowBasedBumpFunctions.phiThree b k x : ℂ))) ξ‖ ≤
      C_absDerivFourierPhiThreeLe m := by
  have hformula : FourierTransform.fourier
      (fun x : ℝ ↦ (windowBasedBumpFunctions.phiThree b k x : ℂ)) =
      aux_phiThree.factorA k * aux_phiThreeBC.B b k * aux_phiThreeBC.C b := by
    funext x
    rw [fourierPhiThreeEq]
    rfl
  by_cases hk : (-2 : ℤ) ≤ k
  · rw [hformula]
    change ‖iteratedDeriv m
      (aux_phiThree.factorA k * aux_phiThreeBC.B b k * aux_phiThreeBC.C b) ξ‖ ≤
      aux_phiThreeProduct.D C_uniPair m
    have hC : (1 : ℝ) ≤ C_uniPair := by norm_num [C_uniPair]
    refine aux_phiThreeProduct.triple_profile_bound C_uniPair hC
      (aux_phiThree.factorA k) (aux_phiThreeBC.B b k) (aux_phiThreeBC.C b)
      (aux_phiThree.factorA_contDiff k 3) (aux_phiThreeBC.B_contDiff b k)
      (aux_phiThreeBC.C_contDiff b)
      ξ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ m hm
    · exact aux_phiThree.factorA_deriv_zero_le k ξ hξ
    · simpa only using aux_phiThree.factorA_deriv_one_le k ξ
    · exact aux_phiThree.factorA_deriv_two_le k hk ξ
    · exact aux_phiThree.factorA_deriv_three_le k hk ξ
    · exact aux_phiThreeBC.B_zero_bound b k ξ
    · have h := aux_phiThreeBC.B_deriv_bound b 1 (by omega) k hk ξ
      norm_num at h ⊢
      exact h
    · have h := aux_phiThreeBC.B_deriv_bound b 2 (by omega) k hk ξ
      norm_num at h ⊢
      exact h
    · have h := aux_phiThreeBC.B_deriv_bound b 3 (by omega) k hk ξ
      norm_num at h ⊢
      exact h
    · exact aux_phiThreeBC.C_zero_bound b ξ
    · have h := aux_phiThreeBC.C_deriv_bound b 1 (by omega) ξ
      norm_num at h ⊢
      exact h
    · have h := aux_phiThreeBC.C_deriv_bound b 2 (by omega) ξ
      norm_num at h ⊢
      exact h
    · have h := aux_phiThreeBC.C_deriv_bound b 3 (by omega) ξ
      norm_num at h ⊢
      exact h
  · have hk' : k < -2 := by omega
    have hBeq : aux_phiThreeBC.B b k = aux_phiThreeSmall.B b k := by rfl
    have hCeq : aux_phiThreeBC.C b = aux_phiThreeSmall.C b := by rfl
    have hBC : aux_phiThreeBC.B b k * aux_phiThreeBC.C b = 0 := by
      rw [hBeq, hCeq]
      exact aux_phiThreeSmall.B_mul_C_zero b k hk'
    have hprod : aux_phiThree.factorA k * aux_phiThreeBC.B b k * aux_phiThreeBC.C b = 0 := by
      rw [mul_assoc, hBC]
      simp
    rw [hformula, hprod]
    interval_cases m <;> norm_num [C_absDerivFourierPhiThreeLe, C_uniPair]
end Auto
