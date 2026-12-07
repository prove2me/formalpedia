-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.PolarCoordinateComparison.toM_iso
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:31:47.526221+00:00
-- url     : https://prove2.me/submissions/07ca0b19-17fa-4e20-8eb7-0133ef6ff052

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
theorem solution (N : ℕ) (g : Formalism.BasicNotions.UpqT N 0) :
    toM (iso N g) = reindex (eN N) (eN N) (Formalism.BasicNotions.UpqT.mat g) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
