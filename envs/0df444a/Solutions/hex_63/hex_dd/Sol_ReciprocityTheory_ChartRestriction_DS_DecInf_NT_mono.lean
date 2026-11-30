-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.DecInf.NT_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T17:05:36.031187+00:00
-- url     : https://prove2.me/submissions/74dc4b08-4c4c-4d1a-8e0d-e1e4d9ed0b13

import Definitions.hex_2a.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundJ
import Definitions.hex_9e.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormula
import Definitions.hex_79.hex_fa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_FormBSelfLe
import Theorems.hex_e1.hex_48.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_NE_mono

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ} {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
namespace ReciprocityTheory.ChartRestriction.DS.DecInf
theorem _root_.solution (E : Fin n → Fin n → Module.End ℂ D) {j j' : ℕ} (h : j ≤ j') (f : Fin n → D) :
    NT E j f ≤ NT E j' f :=
  sum_le_sum fun _ _ => NE_mono E h _
end ReciprocityTheory.ChartRestriction.DS.DecInf
