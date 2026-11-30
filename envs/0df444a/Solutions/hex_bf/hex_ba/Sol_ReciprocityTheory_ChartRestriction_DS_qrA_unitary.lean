-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.qrA_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T11:45:37.259113+00:00
-- url     : https://prove2.me/submissions/e6a49615-820c-4c88-9c88-f1ec3b0d3aeb

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_d9.hex_91.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_QrMapMeasurableSetImage
import Theorems.hex_a3.hex_4a.Thm_ReciprocityTheory_ChartRestriction_DS_qrA_Jm_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (k : UNgrp N) : (toM k)ᴴ * toM k = 1 := by
  have h : (toM k)ᴴ * Jm (fun _ : Fin N => true) * toM k = Jm (fun _ : Fin N => true) := k.2
  rwa [qrA_Jm_one, Matrix.mul_one] at h
end ReciprocityTheory.ChartRestriction.DS
