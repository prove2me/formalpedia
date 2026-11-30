-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet.restore
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:15:10.936391+00:00
-- url     : https://prove2.me/submissions/996033a2-2cb9-4bae-9e43-cb57cd730ea7

import Definitions.hex_a8.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriHaar
import Definitions.hex_92.hex_7c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriUniq
import Theorems.hex_e7.hex_14.Thm_ReciprocityTheory_ChartRestriction_DS_PositiveTriangularSet_ms_triPos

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
variable {N : ℕ}
open ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet
namespace ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet
theorem _root_.solution (κ : Measure (TriCo N)) (hκ0 : κ (triPos N)ᶜ = 0) :
    (κ.comap Subtype.val : Measure (TG N)).map Subtype.val = κ := by
  rw [map_comap_subtype_coe ms_triPos]
  exact Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hκ0)
end ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet
