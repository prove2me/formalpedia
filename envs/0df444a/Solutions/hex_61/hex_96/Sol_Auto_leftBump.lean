-- Prove2me | solution 1 for Auto.leftBump
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:16:28.270469+00:00
-- url     : https://prove2.me/submissions/755e0852-ee33-4292-89ba-d1acebcb31dd

module
public import Definitions.hex_32.hex_77.Def_LeanNct_Auto_Reduction_TwistedAverages
public import Definitions.hex_3f.hex_bb.Def_LeanNct_Auto_Reduction_AToLambda
public import Definitions.hex_5b.hex_d1.Def_LeanNct_Auto_Reduction_WindowsAndPairs
public import Definitions.hex_19.hex_8d.Def_LeanNct_Auto_Reduction_BumpFunctions
public import Definitions.hex_d9.hex_6b.Def_LeanNct_Auto_Reduction_SmoothingDecomposition
public import Definitions.hex_65.hex_1d.Def_LeanNct_Auto_Reduction_Miscellany
public import Definitions.hex_3e.hex_e1.Def_LeanNct_Auto_Reduction_OnDiagonalOffDiagonal
public import Definitions.hex_3b.hex_3f.Def_LeanNct_Auto_Reduction_FinalReduction
public import Theorems.hex_87.hex_a4.Thm_Auto_aux_mainBumpOne_variationBound_const_mul
public import Theorems.hex_d2.hex_6e.Thm_Auto_mainAuxTwo
public import Theorems.hex_e0.hex_f2.Thm_Auto_aux_mainBumpTwo_variationBound_of_oneRescaled
public import Theorems.hex_05.hex_d8.Thm_Auto_aux_leftBump_psi_apply
public import Theorems.hex_ec.hex_76.Thm_Auto_aux_leftBump_psi_hypotheses
public import Theorems.hex_51.hex_e4.Thm_Auto_aux_leftBump_phiOne_eq_scaled_thetaTilde

set_option autoImplicit true
@[expose] public section
public section
open Auto
open MeasureTheory Set
open scoped BigOperators ENNReal FourierTransform Real
noncomputable section
namespace Auto
theorem _root_.solution {n : ℕ} (hn : 2 ≤ n)
    (b : windowBasedBumpFunctions) (f : ReductionNormalizedTuple n) (k : ℤ)
    (hk : k ≤ -1) :
    aux_variationBound (C_leftBump n * (2 : ℝ) ^ (2 * k))
      (windowBasedBumpFunctions.phiOne b k) f.1 := by
  have _ := hk
  let c : ℝ := (2 : ℝ) ^ 14 * C_uniPair
  have hc : 0 < c := by
    dsimp [c]
    norm_num [C_uniPair]
  have hmain : aux_variationBound (C_mainAuxTwo n)
      (fun x => aux_leftBump_psi b x) f.1 :=
    mainAuxTwo hn (aux_leftBump_psi b) (aux_leftBump_psi_hypotheses b) f
  have htheta' := aux_mainBumpOne_variationBound_const_mul c hc.le (C_mainAuxTwo n)
    (fun x => aux_leftBump_psi b x) f.1 hmain
  have hC : c ^ 2 * C_mainAuxTwo n = C_leftBump n := by
    dsimp [c, C_leftBump]
    ring
  have hfun : (fun x => c * aux_leftBump_psi b x) =
      windowBasedBumpFunctions.thetaTilde b := by
    funext x
    rw [aux_leftBump_psi_apply]
    change c * (c⁻¹ * windowBasedBumpFunctions.thetaTilde b x) =
      windowBasedBumpFunctions.thetaTilde b x
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [hC, hfun] at htheta'
  let a : ℝ := (2 : ℝ) ^ k
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hcomp : aux_oneRescaled a⁻¹
      (aux_oneRescaled a (windowBasedBumpFunctions.thetaTilde b)) =
      windowBasedBumpFunctions.thetaTilde b := by
    funext x
    unfold aux_oneRescaled
    field_simp [ha.ne']
  rw [← hcomp] at htheta'
  have hrescaled := aux_mainBumpTwo_variationBound_of_oneRescaled a⁻¹ (inv_pos.mpr ha)
    (C_leftBump n) (aux_oneRescaled a (windowBasedBumpFunctions.thetaTilde b))
    f.1 htheta'
  have hphi' := aux_mainBumpOne_variationBound_const_mul a ha.le (C_leftBump n)
    (aux_oneRescaled a (windowBasedBumpFunctions.thetaTilde b)) f.1 hrescaled
  have hphifun : (fun x => a * aux_oneRescaled a
      (windowBasedBumpFunctions.thetaTilde b) x) =
      windowBasedBumpFunctions.phiOne b k := by
    funext x
    dsimp [a]
    exact congrFun (aux_leftBump_phiOne_eq_scaled_thetaTilde b k).symm x
  have hCscale : a ^ 2 * C_leftBump n =
      C_leftBump n * (2 : ℝ) ^ (2 * k) := by
    dsimp [a]
    calc
      ((2 : ℝ) ^ k) ^ 2 * C_leftBump n =
          C_leftBump n * ((2 : ℝ) ^ k) ^ 2 := by ring
      _ = C_leftBump n * (2 : ℝ) ^ (k * 2) := by
        rw [zpow_mul]
        rfl
      _ = C_leftBump n * (2 : ℝ) ^ (2 * k) := by
        congr 2
        ring
  rw [hCscale, hphifun] at hphi'
  exact hphi'
end Auto
