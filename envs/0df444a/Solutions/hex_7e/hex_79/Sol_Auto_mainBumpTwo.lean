-- Prove2me | solution 1 for Auto.mainBumpTwo
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T03:16:27.644522+00:00
-- url     : https://prove2.me/submissions/d8ccc602-8bcb-43cf-94fd-e30dce5917e2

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
public import Theorems.hex_bf.hex_41.Thm_Auto_aux_mainBumpTwo_phiThree_eq_rescaled
public import Theorems.hex_e7.hex_70.Thm_Auto_aux_mainBumpTwo_C_absDerivFourierTPhiThreeLe_two_pos
public import Theorems.hex_7f.hex_ed.Thm_Auto_aux_mainBumpTwo_psi_apply
public import Theorems.hex_83.hex_00.Thm_Auto_aux_mainBumpTwo_psi_hypotheses
public import Theorems.hex_e0.hex_f2.Thm_Auto_aux_mainBumpTwo_variationBound_of_oneRescaled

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
    (hk : -2 ≤ k) :
    aux_variationBound (C_mainBumpTwo n * (2 : ℝ) ^ (-2 * k))
      (windowBasedBumpFunctions.phiZero b k) f.1 := by
  have _ := hk
  let c : ℝ := C_absDerivFourierTPhiThreeLe 2
  have hc : 0 < c := aux_mainBumpTwo_C_absDerivFourierTPhiThreeLe_two_pos
  have hmain : aux_variationBound (C_mainAuxTwo n)
      (fun x ↦ aux_mainBumpTwo_psi b k x) f.1 :=
    mainAuxTwo hn (aux_mainBumpTwo_psi b k)
      (aux_mainBumpTwo_psi_hypotheses b k) f
  have hphiThree' := aux_mainBumpOne_variationBound_const_mul c hc.le
    (C_mainAuxTwo n) (fun x ↦ aux_mainBumpTwo_psi b k x) f.1 hmain
  have hC : c ^ 2 * C_mainAuxTwo n = C_mainBumpTwo n := by
    dsimp [c]
    rw [C_mainBumpTwo]
    ring
  have hfun : (fun x ↦ c * aux_mainBumpTwo_psi b k x) =
      windowBasedBumpFunctions.phiThree b k := by
    funext x
    rw [aux_mainBumpTwo_psi_apply]
    change c * (c⁻¹ * windowBasedBumpFunctions.phiThree b k x) =
      windowBasedBumpFunctions.phiThree b k x
    rw [← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
  rw [hC, hfun] at hphiThree'
  let a : ℝ := (2 : ℝ) ^ k
  have ha : 0 < a := by
    dsimp [a]
    positivity
  have hrescaled' := aux_mainBumpOne_variationBound_const_mul a⁻¹
    (inv_nonneg.mpr ha.le) (C_mainBumpTwo n)
    (windowBasedBumpFunctions.phiThree b k) f.1 hphiThree'
  have hfunrescaled : (fun x ↦ a⁻¹ * windowBasedBumpFunctions.phiThree b k x) =
      aux_oneRescaled ((2 : ℝ) ^ (-k)) (windowBasedBumpFunctions.phiZero b k) := by
    funext x
    rw [aux_mainBumpTwo_phiThree_eq_rescaled]
    dsimp [a]
    field_simp [show (2 : ℝ) ^ k ≠ 0 by positivity]
  rw [hfunrescaled] at hrescaled'
  have hrescaled := aux_mainBumpTwo_variationBound_of_oneRescaled ((2 : ℝ) ^ (-k))
    (by positivity) ((a⁻¹) ^ 2 * C_mainBumpTwo n)
    (windowBasedBumpFunctions.phiZero b k) f.1 hrescaled'
  have hCscale : (a⁻¹) ^ 2 * C_mainBumpTwo n =
      C_mainBumpTwo n * (2 : ℝ) ^ (-2 * k) := by
    dsimp [a]
    rw [← zpow_neg]
    rw [show (-2 * k : ℤ) = (-k) * 2 by ring, zpow_mul]
    exact mul_comm _ _
  rw [hCscale] at hrescaled
  exact hrescaled
end Auto
