-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerS5F.initial_gradient_le_LR
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T12:03:34.137459+00:00
-- url     : https://prove2.me/submissions/332433c3-0206-4d2c-bba4-344d12a672ed

import Definitions.hex_1b.hex_b8.Def_V7_Proofs_Stage5AboveTwoLowerS5F_LocalTrialAdapter
import Definitions.hex_3e.hex_77.Def_V7_Proofs_Stage3BelowTwoS3F_AnalyticBridge
import Definitions.hex_94.hex_91.Def_V7_Proofs_Stage1E03_Semantics
import Definitions.hex_2f.hex_ce.Def_V7_Proofs_Stage5AboveTwoLowerS5F_UpperAnalytic
import Theorems.hex_8f.hex_eb.Thm_V7_Stage5AboveTwoLowerS5F_minimizer_gradient_zero
import Theorems.hex_e0.hex_9e.Thm_O3_Stage8EuclideanRadius_exists_minimizer_at_radius
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_63.hex_a9.Thm_V7_Stage3BelowTwoS3F_exists_minimizer_at_radius
attribute [local simp] O3.lpNorm_neg



set_option autoImplicit true
open V7 V7.Stage5AboveTwoLowerS5F
namespace V7.Stage5AboveTwoLowerS5F
theorem _root_.solution (inst : PositiveInstance p d x0)
    (hp : 2 < p) {L R : ℝ} (hL : 0 < L)
    (hinstL : inst.L = L) (hinstR : inst.R ≤ R) :
    lpNorm (conjugateExponent p) (inst.oracle.gradient x0) ≤ L * R := by
  obtain ⟨xstar, hxstar, hradius⟩ :=
    Stage3BelowTwoS3F.exists_minimizer_at_radius inst (by linarith : 1 < p)
  have hgstar := minimizer_gradient_zero inst hxstar
  have hsmooth := inst.smooth x0 xstar
  rw [hgstar, sub_zero, hinstL] at hsmooth
  have hdist : O3.lpNorm p (x0 - xstar) = inst.R := by
    rw [show x0 - xstar = -(xstar - x0) by module, O3.lpNorm_neg]
    exact hradius
  rw [hdist] at hsmooth
  calc
    lpNorm (conjugateExponent p) (inst.oracle.gradient x0) ≤ L * inst.R := hsmooth
    _ ≤ L * R := mul_le_mul_of_nonneg_left hinstR hL.le
end V7.Stage5AboveTwoLowerS5F
