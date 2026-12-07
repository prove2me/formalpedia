-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.DS.kdT_snd
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:53:12.206743+00:00
-- url     : https://prove2.me/submissions/5da19086-93c3-462d-b8fb-ae2ad9e44b2c

import Definitions.hex_d3.hex_76.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KDensA
import Definitions.hex_eb.hex_f1.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_KDensB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
theorem solution (ε : Fin n → Bool) (w : KCo ε) : (kdT ε w).2 = kdCoS ε w false := by 
  rfl
