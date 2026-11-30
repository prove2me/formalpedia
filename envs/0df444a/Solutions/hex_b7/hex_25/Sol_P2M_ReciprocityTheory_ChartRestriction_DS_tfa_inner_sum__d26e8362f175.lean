-- Prove2me | solution 1 for P2M_ReciprocityTheory_ChartRestriction_DS_tfa_inner_sum__d26e8362f175
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T17:03:21.179983+00:00
-- url     : https://prove2.me/submissions/4997ca50-5b90-4710-8355-e4c00b435712

import Definitions.hex_d1.hex_71.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_Decomp
import Definitions.hex_a6.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_AnalyticVectors_Unitary
import Definitions.hex_0a.hex_87.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaA
import Definitions.hex_6b.hex_fe.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaM
import Definitions.hex_9e.hex_28.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormula
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner
import Theorems.hex_03.hex_59.Thm_ReciprocityTheory_ChartRestriction_DS_USum_inner_sum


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
variable {n : ℕ}
open MeasureTheory
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
    (x : Fin n → D) (y : D) : inner ℂ (y : H) (((∑ r, x r : D)) : H) = ∑ r, inner ℂ (y : H) ((x r : D) : H) := by
  rw [Submodule.coe_sum, inner_sum]
end ReciprocityTheory.ChartRestriction.DS
