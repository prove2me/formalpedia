-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.DecInf.NT_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T17:05:25.700135+00:00
-- url     : https://prove2.me/submissions/400c7c84-b8fc-4d11-803b-5ddcf199183c

import Definitions.hex_2a.hex_34.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_DecBoundJ
import Definitions.hex_9e.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormula
import Definitions.hex_79.hex_fa.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_FormBSelfLe
import Theorems.hex_40.hex_46.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_NE_nonneg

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
theorem _root_.solution (E : Fin n → Fin n → Module.End ℂ D) (j : ℕ) (f : Fin n → D) : 0 ≤ NT E j f :=
  sum_nonneg fun _ _ => NE_nonneg E j _
end ReciprocityTheory.ChartRestriction.DS.DecInf
