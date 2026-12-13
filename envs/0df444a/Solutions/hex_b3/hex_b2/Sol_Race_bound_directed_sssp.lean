-- Prove2me | solution 1 for Race.bound_directed_sssp
-- status  : ACCEPTED   (prove)
-- author  : @Max Petersen
-- created : 2026-12-13T19:36:40.047896+00:00
-- url     : https://prove2.me/submissions/95c83e49-2027-459f-bceb-4e97ce503482

import Definitions.hex_aa.hex_2e.Def_TSubmissionDijkstraRow
set_option autoImplicit false
open Frontier Frontier.RAM WExpr Stmt NNReal ENNReal
open BigOSpeedrun.DirectedSSSP
open Submission.DijkstraProg Submission.DijkstraModel Submission.DijkstraDecode
open Submission.DijkstraSim Submission.DijkstraHeap Submission.DijkstraMain
open Submission.DijkstraRow
theorem solution : BigOSpeedrun.DirectedSSSP.Bound ((1 : ℚ) / 1) ((6 : ℚ) / 1) ((1 : ℚ) / 1) ((7 : ℚ) / 1) ((0 : ℚ) / 1) := by
  refine ⟨Submission.DijkstraProg.p1, ?_, 20000, by norm_num, 16, by norm_num, Submission.DijkstraRow.clause1, Submission.DijkstraRow.clause2⟩
  intro G s
  obtain ⟨f, r, hr, hs, _⟩ := Submission.DijkstraRow.clause2 G s
  exact ⟨f, r, hr, hs⟩
