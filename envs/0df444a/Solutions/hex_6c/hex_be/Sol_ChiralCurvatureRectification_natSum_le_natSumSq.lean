-- Prove2me | solution 1 for ChiralCurvatureRectification.natSum_le_natSumSq
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T10:15:13.655432+00:00
-- url     : https://prove2.me/submissions/d84291eb-c4ba-45ad-badf-a232a9f4bf50

import Definitions.hex_ef.hex_57.Def_ChiralCurvatureRectification_8BF9FQ

open ChiralCurvatureRectification ChiralCurvatureRectification.ZOmega ZOmega

theorem solution (ms : List Nat) : natSum ms ≤ natSumSq ms := by
  induction ms with
  | nil => simp [natSum, natSumSq]
  | cons m rest ih =>
    simp only [natSum, natSumSq]
    have hm : m ≤ m * m := by
      cases m with
      | zero => omega
      | succ k =>
        have : (k + 1) * (k + 1) = (k + 1) + k * (k + 1) := by grind
        omega
    omega
