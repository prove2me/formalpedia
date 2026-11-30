-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.tform_cmT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T15:59:39.004132+00:00
-- url     : https://prove2.me/submissions/f5f333f6-5a39-44e6-9444-85a4828bafa4

import Definitions.hex_68.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeB
import Definitions.hex_8c.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFock
import Definitions.hex_7e.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CARUnit
import Definitions.hex_c2.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SchSharpA
import Theorems.hex_f2.hex_21.Thm_ReciprocityTheory_ChartRestriction_DS_tform_conj
import Theorems.hex_dd.hex_a3.Thm_ReciprocityTheory_ChartRestriction_DS_tform_cpT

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
theorem _root_.solution (i a : Fin n) (y y' : TensorProduct ℂ M (Fock n)) :
    tform (cmT i a y) y' = tform y (cpT i a y') := by
  rw [← tform_conj y' (cmT i a y), ← tform_cpT, tform_conj]
end ReciprocityTheory.ChartRestriction.DS
