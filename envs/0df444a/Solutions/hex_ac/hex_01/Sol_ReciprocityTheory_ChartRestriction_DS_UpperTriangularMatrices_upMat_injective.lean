-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.UpperTriangularMatrices.upMat_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T14:18:03.701872+00:00
-- url     : https://prove2.me/submissions/101d6abd-3c91-4236-888c-676cde4813ed

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_28.hex_05.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriHaarA
import Theorems.hex_e2.hex_63.Thm_ReciprocityTheory_ChartRestriction_DS_UpperTriangularMatrices_triCoOf_upMat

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.UpperTriangularMatrices
open ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.S7
variable {N : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.UpperTriangularMatrices
theorem _root_.solution : Function.Injective (upMat (N := N)) := by
  intro s t h
  rw [← triCoOf_upMat s, ← triCoOf_upMat t, h]
end ReciprocityTheory.ChartRestriction.DS.UpperTriangularMatrices
