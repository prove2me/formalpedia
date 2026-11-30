-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.tform_eT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:44:19.76591+00:00
-- url     : https://prove2.me/submissions/c151448a-b378-4191-a60d-3da65a94254b

import Definitions.hex_68.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeB
import Definitions.hex_8c.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFock
import Definitions.hex_7e.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CARUnit
import Definitions.hex_c2.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SchSharpA
import Theorems.hex_aa.hex_41.Thm_ReciprocityTheory_ChartRestriction_DS_tco_map_left

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ} {M : Type*} [NormedAddCommGroup M] [InnerProductSpace ℂ M]
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {ε : Fin n → Bool} {E : Fin n → Fin n → Module.End ℂ M} (hU : IsInfUnitary ε E) (a b : Fin n)
    (y y' : TensorProduct ℂ M (Fock n)) :
    tform (eT E a b y) y' = adjSign ε a b * tform y (eT E b a y') := by
  unfold tform eT
  simp only [tco_map_left, mul_sum]
  exact sum_congr rfl fun s _ => hU a b _ _
end ReciprocityTheory.ChartRestriction.DS
