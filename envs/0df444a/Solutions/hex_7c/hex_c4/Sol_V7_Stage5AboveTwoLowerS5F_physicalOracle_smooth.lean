-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.physicalOracle_smooth
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T21:44:14.045561+00:00
-- url     : https://prove2.me/submissions/7f282226-f29b-43ee-9564-825814c59948

import Definitions.hex_d7.hex_08.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PhysicalScaling
import Mathlib.Data.Real.Pointwise
import Definitions.hex_a0.hex_63.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PhysicalAnalytic
import Theorems.hex_79.hex_2d.Thm_V7_Stage5AboveTwoLowerS5F_physicalBackward_sub
import Theorems.hex_0f.hex_25.Thm_O3_Stage2RouteC_lpNorm_smul
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_4f.hex_c1.Thm_O3_one_lt_conjugateExponent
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
theorem _root_.solution {p : ℝ} {d : ℕ} (hp : 2 < p) (x0 : Point d)
    {L R rT : ℝ} (hL : 0 < L) (hR : 0 < R) (hrT : 0 < rT)
    (bar : PairOracle d) (hsmooth : IsLpSmooth p 1 bar) :
    IsLpSmooth p L (physicalOracle x0 L R rT bar) := by
  intro x y
  let B := L * R / rT
  have hB : 0 < B := by dsimp [B]; positivity
  have hq := O3.one_lt_conjugateExponent (by linarith : 1 < p)
  change lpNorm (conjugateExponent p)
      (B • bar.gradient (physicalBackward x0 R rT x) -
        B • bar.gradient (physicalBackward x0 R rT y)) ≤ L * lpNorm p (x - y)
  rw [← smul_sub]
  change O3.lpNorm (conjugateExponent p)
      (B • (bar.gradient (physicalBackward x0 R rT x) -
        bar.gradient (physicalBackward x0 R rT y))) ≤ _
  rw [O3.Stage2RouteC.lpNorm_smul hq.le,
    abs_of_pos hB]
  have hb := hsmooth (physicalBackward x0 R rT x)
    (physicalBackward x0 R rT y)
  rw [one_mul, physicalBackward_sub,
    O3.Stage2RouteC.lpNorm_smul (by linarith : 1 ≤ p),
    abs_of_pos (div_pos hrT hR)] at hb
  calc
    B * lpNorm (conjugateExponent p)
        (bar.gradient (physicalBackward x0 R rT x) -
          bar.gradient (physicalBackward x0 R rT y)) ≤
      B * ((rT / R) * lpNorm p (x - y)) :=
        mul_le_mul_of_nonneg_left hb hB.le
    _ = L * lpNorm p (x - y) := by
      dsimp [B]
      field_simp [hR.ne', hrT.ne']
      <;> ring
end V7.Stage5AboveTwoLowerS5F
