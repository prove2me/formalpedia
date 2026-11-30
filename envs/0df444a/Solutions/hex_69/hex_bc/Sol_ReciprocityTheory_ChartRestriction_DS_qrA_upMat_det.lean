-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.qrA_upMat_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:17:05.038154+00:00
-- url     : https://prove2.me/submissions/fc0a308a-e697-401b-8876-5f611eb6d966

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_d9.hex_91.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_QrMapMeasurableSetImage
import Theorems.hex_d6.hex_77.Thm_ReciprocityTheory_ChartRestriction_DS_qrA_upMat_tri
import Theorems.hex_c9.hex_22.Thm_ReciprocityTheory_ChartRestriction_DS_qrA_upMat_diag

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
theorem _root_.solution (t : TriCo N) : (upMat t).det = ∏ j, ((t.1 j : ℝ) : ℂ) := by
  rw [Matrix.det_of_upperTriangular (qrA_upMat_tri t)]
  exact Finset.prod_congr rfl fun i _ => qrA_upMat_diag t i
end ReciprocityTheory.ChartRestriction.DS
