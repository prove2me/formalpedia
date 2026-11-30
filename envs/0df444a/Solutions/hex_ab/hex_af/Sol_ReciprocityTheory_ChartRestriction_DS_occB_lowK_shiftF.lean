-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.occB_lowK_shiftF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-30T16:17:40.421499+00:00
-- url     : https://prove2.me/submissions/9cc87b31-2f81-486c-a477-01f4e483db32

import Definitions.hex_98.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_FormulaF
import Definitions.hex_60.hex_19.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_HidaSetting
import Definitions.hex_34.hex_31.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_ExistsKEquivariantMap
import Definitions.hex_c8.hex_99.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_AestronglyMeasurablePsiInner
import Definitions.hex_3f.hex_ea.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CuspProjectionOrthogonality
import Definitions.hex_59.hex_0f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_OccBLowKShiftF
import Theorems.hex_e6.hex_a8.Thm_ReciprocityTheory_ChartRestriction_DS_lowWeight_shifted


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (dual : Bool) (ε : Fin n → Bool) (lam : Fin n → ℝ) (s : Fin n) :
    lowK ε (shiftF dual lam s) = cond dual (lowK ε lam - Pi.single s 1) (lowK ε lam + Pi.single s 1) := by
  exact lowWeight_shifted dual ε lam s
end ReciprocityTheory.ChartRestriction.DS
