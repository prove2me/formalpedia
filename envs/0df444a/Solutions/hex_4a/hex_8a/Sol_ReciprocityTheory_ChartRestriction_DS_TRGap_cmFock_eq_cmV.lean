-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.cmFock_eq_cmV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:06:21.165837+00:00
-- url     : https://prove2.me/submissions/70c34cd3-6637-465a-9f3f-fdbc2639b8d7

import Definitions.hex_d2.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_IsPhysSet
import Definitions.hex_ab.hex_ca.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AdMatConjTranspose
import Theorems.hex_7b.hex_26.Thm_ReciprocityTheory_ChartRestriction_DS_TRGap_dualV_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.TRGap
variable {n : ℕ} {ε : Fin n → Bool}
namespace ReciprocityTheory.ChartRestriction.DS.TRGap
theorem _root_.solution (i a : Fin n) : cmFock i a = cmV (Pi.single (i, a) (1 : ℂ)) := by
  rw [cmV, dualV_single]
  rfl
end ReciprocityTheory.ChartRestriction.DS.TRGap
