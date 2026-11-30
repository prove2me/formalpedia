-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.physicalOracle_coordinateGradient
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:41:52.486186+00:00
-- url     : https://prove2.me/submissions/a552662d-f50a-4987-8509-faed9d0774b1

import Definitions.hex_d7.hex_08.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PhysicalScaling
import Mathlib.Data.Real.Pointwise
import Definitions.hex_a0.hex_63.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PhysicalAnalytic
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_b9.hex_6c.Thm_O3_Stage2RouteD_pairing_smul_left
import Theorems.hex_36.hex_3a.Thm_O3_Stage2RouteD_pairing_smul_right
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_c8.hex_3b.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_succ
import Theorems.hex_95.hex_54.Thm_V7_Stage5AboveTwoLowerS5F_prefixState_zero
import Theorems.hex_79.hex_e9.Thm_V7_Stage5AboveTwoLower_S5AGlobalC2_assemblePiCLM_apply
import Theorems.hex_96.hex_c2.Thm_V7_Stage5AboveTwoLower_S5ARepair_kernelHessian_apply
import Theorems.hex_41.hex_0f.Thm_V7_Stage5AboveTwoLower_S5ARepair_pairingCLM_apply
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage5AboveTwoLower.S5AGlobalC2.assemblePiCLM_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.kernelHessian_apply
attribute [local simp] V7.Stage5AboveTwoLower.S5ARepair.pairingCLM_apply
attribute [local simp] V7.Stage5AboveTwoLowerS5F.prefixState_succ
attribute [local simp] V7.Stage5AboveTwoLowerS5F.prefixState_zero



set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
open scoped Pointwise
namespace V7.Stage5AboveTwoLowerS5F
theorem _root_.solution {p : ℝ} {d : ℕ} (x0 : Point d)
    {L R rT : ℝ} (hL : 0 < L) (hR : 0 < R) (hrT : 0 < rT)
    (bar : PairOracle d) (hgrad : O3.IsCoordinateGradient bar.value bar.gradient) :
    O3.IsCoordinateGradient (physicalOracle x0 L R rT bar).value
      (physicalOracle x0 L R rT bar).gradient := by
  intro x
  let a := rT / R
  let A := L * R ^ (2 : ℕ) / rT ^ (2 : ℕ)
  let B := L * R / rT
  let z := physicalBackward x0 R rT x
  have hinner : HasFDerivAt (physicalBackward x0 R rT)
      (a • ContinuousLinearMap.id ℝ (Point d)) x := by
    change HasFDerivAt (fun y : Point d => a • (y - x0))
      (a • ContinuousLinearMap.id ℝ (Point d)) x
    fun_prop
  have hbase := (hgrad z).1.hasFDerivAt
  have hcomp := hbase.comp x hinner
  have hscaled := hcomp.const_mul A
  have hAB : A * a = B := by
    dsimp [A, a, B]
    field_simp [hR.ne', hrT.ne']
    <;> ring
  constructor
  · simpa [physicalOracle, A, z] using hscaled.differentiableAt
  · intro h
    have heq := congrArg (fun F : Point d →L[ℝ] ℝ => F h) hscaled.fderiv
    change fderiv ℝ (physicalOracle x0 L R rT bar).value x h =
      pairing ((physicalOracle x0 L R rT bar).gradient x) h
    rw [show fderiv ℝ (physicalOracle x0 L R rT bar).value x h =
        (A • fderiv ℝ bar.value z ∘L
          (a • ContinuousLinearMap.id ℝ (Point d))) h by
      simpa [physicalOracle, A, z, Function.comp_apply] using heq]
    simp only [ContinuousLinearMap.smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [(hgrad z).2]
    rw [O3.Stage2RouteD.pairing_smul_right]
    change A * (a * pairing (bar.gradient z) h) =
      pairing (B • bar.gradient z) h
    calc
      _ = B * pairing (bar.gradient z) h := by rw [← mul_assoc, hAB]
      _ = pairing (B • bar.gradient z) h :=
        (O3.Stage2RouteD.pairing_smul_left B (bar.gradient z) h).symm
end V7.Stage5AboveTwoLowerS5F
