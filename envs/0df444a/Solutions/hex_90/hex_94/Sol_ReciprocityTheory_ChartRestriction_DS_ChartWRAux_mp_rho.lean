-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.ChartWRAux.mp_rho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:23:11.455917+00:00
-- url     : https://prove2.me/submissions/96eeca66-5e79-439a-b689-d05177830738

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_6e.hex_0a.Def_Lemmata_CurryModusPonens_CurryMp
import Definitions.hex_78.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_ChartWRA
import Theorems.hex_b0.hex_99.Thm_ReciprocityTheory_ChartRestriction_DS_ChartWRAux_measurePreserving_rho_reorder
import Theorems.hex_49.hex_e3.Thm_ReciprocityTheory_ChartRestriction_DS_ChartWRAux_rho_reorder_eq_rho

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory Set
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.ChartWRAux
variable {N : ℕ}
attribute [local instance] ReciprocityTheory.ChartRestriction.DS.ChartWRAux.volTri
attribute [local instance] ReciprocityTheory.ChartRestriction.DS.ChartWRAux.volUCo
namespace ReciprocityTheory.ChartRestriction.DS.ChartWRAux
theorem _root_.solution : MeasurePreserving (rho (N := N)) volume volume := by
  rw [← rho_reorder_eq_rho]; exact measurePreserving_rho_reorder
end ReciprocityTheory.ChartRestriction.DS.ChartWRAux
