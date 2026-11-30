-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.ChartWRAux.measurePreserving_second_reorder
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:43:15.59652+00:00
-- url     : https://prove2.me/submissions/495a40bc-d5e2-4084-8cb2-dead4c802896

import Definitions.hex_fa.hex_b3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_TriDens
import Definitions.hex_6e.hex_0a.Def_Lemmata_CurryModusPonens_CurryMp
import Definitions.hex_78.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HaarVolumes_ChartWRA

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
theorem _root_.solution : MeasurePreserving (e2 (N := N)) volume volume := by
  have h1 := (volume_measurePreserving_arrowProdEquivProdArrow ℝ ℝ (Fin N)).symm _
  have h2 := volume_preserving_pi (fun _ : Fin N => (Complex.volume_preserving_equiv_real_prod).symm _)
  exact h2.comp h1
end ReciprocityTheory.ChartRestriction.DS.ChartWRAux
