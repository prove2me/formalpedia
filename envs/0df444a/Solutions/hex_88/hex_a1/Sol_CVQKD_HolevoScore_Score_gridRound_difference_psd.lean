-- Prove2me | solution 1 for CVQKD.HolevoScore.Score.gridRound_difference_psd
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:29:09.424033+00:00
-- url     : https://prove2.me/submissions/a87f7757-e232-497f-9f29-089326917107

import Definitions.hex_80.hex_3b.Def_CVQKD_HolevoScore_Geometry
import Definitions.hex_92.hex_dd.Def_CVQKD_HolevoScore_MajorantRounding
import Definitions.hex_6b.hex_e6.Def_CVQKD_HolevoScore_Normalized
import Definitions.hex_8a.hex_5a.Def_CVQKD_HolevoScore_NormalizedRounding

noncomputable section

/-! The manuscript's symbolic decimal-grid rule is checked before the exact
normalisation quotient is taken. No numerical estimate enters this construction. -/
open scoped ComplexOrder
open CVQKD
open CVQKD.HolevoScore
open CVQKD.Parallel.Probability JointHolevoPilot
open CVQKD.HolevoScore.Score

theorem solution (M : Score) {h : ℝ} (hh : 0 < h) :
    ((M.gridRound h).difference M).psd := by
  obtain ⟨hA,hB⟩ := M.gridRound_diagonal_margin hh
  obtain ⟨hR,hI⟩ := M.gridRound_correlation_error hh
  have hR' := abs_le.mp hR
  have hI' := abs_le.mp hI
  have hprod := mul_le_mul hA hB hh.le (le_trans hh.le hA)
  refine ⟨le_trans hh.le hA,le_trans hh.le hB,?_⟩
  change ((M.gridRound h).qR-M.qR)^2+((M.gridRound h).qI-M.qI)^2 ≤
    4*((M.gridRound h).mA-M.mA)*((M.gridRound h).mB-M.mB)
  have hsR : ((M.gridRound h).qR-M.qR)^2 ≤ (h/2)^2 := by
    nlinarith [hR'.1,hR'.2,sq_abs ((M.gridRound h).qR-M.qR)]
  have hsI : ((M.gridRound h).qI-M.qI)^2 ≤ (h/2)^2 := by
    nlinarith [hI'.1,hI'.2,sq_abs ((M.gridRound h).qI-M.qI)]
  nlinarith only [hsR,hsI,hprod,sq_nonneg h]
