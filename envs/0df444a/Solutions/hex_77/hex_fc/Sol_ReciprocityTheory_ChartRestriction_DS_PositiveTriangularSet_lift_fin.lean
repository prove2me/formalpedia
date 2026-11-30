-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet.lift_fin
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T14:15:05.734876+00:00
-- url     : https://prove2.me/submissions/8f96296f-910b-4a30-897d-ce237da5bf51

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
theorem _root_.solution (κ : Measure (TriCo N))
    (hfin : ∀ K : Set (TriCo N), IsCompact K → K ⊆ triPos N → κ K < ⊤) :
    IsFiniteMeasureOnCompacts (κ.comap Subtype.val : Measure (TG N)) :=
  ⟨fun K hK => by
    rw [comap_subtype_coe_apply ms_triPos]
    exact hfin _ (hK.image continuous_subtype_val) (by rintro _ ⟨x, -, rfl⟩; exact x.2)⟩
end ReciprocityTheory.ChartRestriction.DS.PositiveTriangularSet
