-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.physical_minimizerDistance
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T10:48:05.900118+00:00
-- url     : https://prove2.me/submissions/21169da6-00a1-4b25-8217-45b5d47ae32a

import Definitions.hex_d7.hex_08.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PhysicalScaling
import Mathlib.Data.Real.Pointwise
import Definitions.hex_a0.hex_63.Def_V7_Proofs_Stage5AboveTwoLowerS5F_PhysicalAnalytic
import Theorems.hex_ac.hex_6c.Thm_V7_Stage5AboveTwoLowerS5F_physical_minimizer_iff
import Theorems.hex_0f.hex_25.Thm_O3_Stage2RouteC_lpNorm_smul
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_ea.hex_8e.Thm_V7_Stage5AboveTwoLowerS5F_physicalBackward_forward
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
theorem _root_.solution {p : ℝ} (hp : 2 < p) (x0 : Point d)
    {L R rT : ℝ} (hL : 0 < L) (hR : 0 < R) (hrT : 0 < rT)
    (bar : PairOracle d) (hradius : minimizerDistance p bar 0 = rT) :
    minimizerDistance p (physicalOracle x0 L R rT bar) x0 = R := by
  let barDistances : Set ℝ :=
    (fun z : Point d => lpNorm p (z - 0)) '' O3.MinimizerSet bar.value
  let physicalDistances : Set ℝ :=
    (fun x : Point d => lpNorm p (x - x0)) ''
      O3.MinimizerSet (physicalOracle x0 L R rT bar).value
  have hset : physicalDistances = (R / rT) • barDistances := by
    ext s
    constructor
    · rintro ⟨x, hx, rfl⟩
      let z := physicalBackward x0 R rT x
      have hz := (physical_minimizer_iff x0 hL hR hrT bar x).mp hx
      refine ⟨lpNorm p (z - 0), ⟨z, hz, rfl⟩, ?_⟩
      change (R / rT) * lpNorm p (z - 0) = lpNorm p (x - x0)
      rw [show x - x0 = (R / rT) • z by
        dsimp [z, physicalBackward]
        have hscale : (R / rT) * (rT / R) = 1 := by field_simp
        rw [smul_smul, hscale, one_smul]]
      have hn := O3.Stage2RouteC.lpNorm_smul (d := d)
        (by linarith : 1 ≤ p) (R / rT) z
      change (R / rT) * O3.lpNorm p (z - 0) =
        O3.lpNorm p ((R / rT) • z)
      rw [hn, abs_of_pos (div_pos hR hrT)]
      simp
    · rintro ⟨s, ⟨z, hz, rfl⟩, rfl⟩
      refine ⟨physicalForward x0 R rT z, ?_, ?_⟩
      · rw [physical_minimizer_iff x0 hL hR hrT]
        simpa [physicalBackward_forward x0 hR hrT] using hz
      · change lpNorm p (physicalForward x0 R rT z - x0) =
          (R / rT) * lpNorm p (z - 0)
        rw [show physicalForward x0 R rT z - x0 = (R / rT) • z by
          unfold physicalForward; module]
        have hn := O3.Stage2RouteC.lpNorm_smul (d := d)
          (by linarith : 1 ≤ p) (R / rT) z
        change O3.lpNorm p ((R / rT) • z) =
          (R / rT) * O3.lpNorm p (z - 0)
        rw [hn, abs_of_pos (div_pos hR hrT)]
        simp
  unfold minimizerDistance O3.minimizerDistance
  change sInf physicalDistances = R
  rw [hset, Real.sInf_smul_of_nonneg (div_pos hR hrT).le]
  change (R / rT) * minimizerDistance p bar 0 = R
  rw [hradius]
  field_simp [hrT.ne']
end V7.Stage5AboveTwoLowerS5F
