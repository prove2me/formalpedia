-- Prove2me | solution 1 for GeneralCK.CKFast.Band.minors_pos_u230686720_251658240_r125829120_838860800
-- status  : ACCEPTED   (prove)
-- author  : @tianyipeng
-- created : 2026-09-28T17:34:20.33281+00:00
-- url     : https://prove2.me/submissions/5082977f-dc02-408c-a9c6-4c4d7e14504b

import Theorems.hex_96.hex_fe.Thm_GeneralCK_CKFast_Band_minors_pos_u230686720_251658240_r125829120_482344960
import Theorems.hex_56.hex_4e.Thm_GeneralCK_CKFast_Band_minors_pos_u230686720_251658240_r482344960_838860800

theorem solution : ∀ u rho : ℝ, u ∈ Set.Icc (11/40 : ℝ) (3/10 : ℝ) →
    rho ∈ Set.Icc (3/20 : ℝ) (1 : ℝ) → rho < 1 →
      0 < GeneralCK.Correction.Mleft (GeneralCK.H u) (GeneralCK.H (u + rho * (1 / 2 - u))) ∧
      0 < GeneralCK.Correction.Mdet (GeneralCK.H u) (GeneralCK.H (u + rho * (1 / 2 - u))) := by
  intro u rho hu hr hr1
  rcases le_or_gt rho (23/40 : ℝ) with h | h
  · have hr : rho ∈ Set.Icc (3/20 : ℝ) (23/40 : ℝ) := ⟨hr.1, h⟩
    exact GeneralCK.CKFast.Band.minors_pos_u230686720_251658240_r125829120_482344960 u rho hu hr hr1
  · have hr : rho ∈ Set.Icc (23/40 : ℝ) (1 : ℝ) := ⟨h.le, hr.2⟩
    exact GeneralCK.CKFast.Band.minors_pos_u230686720_251658240_r482344960_838860800 u rho hu hr hr1
