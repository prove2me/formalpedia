-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.TRGap.isDer_cpV_cmV
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T15:23:43.944696+00:00
-- url     : https://prove2.me/submissions/6c2385f0-6f01-4cdc-944b-75d521075be4

import Definitions.hex_de.hex_42.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_AlgebraMapInvFf
import Definitions.hex_7b.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_HasDerivAtInvExpCurveEntry
import Definitions.hex_ec.hex_d5.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TraceGap_FfExpWedgeHasDeriv
import Theorems.hex_00.hex_dd.Thm_P2M_ReciprocityTheory_ChartRestriction_DS_TRGap_cpV_cmV__Multi_730692fc6b4e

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
theorem _root_.solution (u w : Fin n × Fin n → ℂ) :
    IsDer (cpV u * cmV w) (LinearMap.smulRight (dualV w) u) := by
  intro p v
  rw [Module.End.mul_apply, cpV_cmV_ιMulti]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LinearMap.smulRight_apply, (ExteriorAlgebra.ιMulti ℂ p).map_update_smul]
end ReciprocityTheory.ChartRestriction.DS.TRGap
