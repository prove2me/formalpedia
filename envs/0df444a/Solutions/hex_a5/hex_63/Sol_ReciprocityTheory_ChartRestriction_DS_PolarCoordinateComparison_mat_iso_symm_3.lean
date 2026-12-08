-- Prove2me | solution 3 for ReciprocityTheory.ChartRestriction.DS.PolarCoordinateComparison.mat_iso_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:15:50.905571+00:00
-- url     : https://prove2.me/submissions/1f675730-1d92-4dca-8fc1-793091ff79d3

import Definitions.hex_9f.hex_07.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_VolUDensity
import Definitions.hex_11.hex_32.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_IntegralGaussEOmPhiOmE
import Definitions.hex_a6.hex_98.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_BridgeA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Filter Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
open ReciprocityTheory.ChartRestriction.DS.PolarCoordinateComparison
variable {N : ℕ}
theorem solution (N : ℕ) (k : UNgrp N) :
    Formalism.BasicNotions.UpqT.mat ((iso N).symm k) = reindex (eN N).symm (eN N).symm (toM k) := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold Formalism.BasicNotions.UpqT.mat; try unfold iso; try unfold symm; first | rfl | omega | ring | norm_num | simp_all | grind)
