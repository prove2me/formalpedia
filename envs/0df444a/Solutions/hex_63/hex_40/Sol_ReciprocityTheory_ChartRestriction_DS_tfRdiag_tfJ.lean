-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.tfRdiag_tfJ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:56:51.500867+00:00
-- url     : https://prove2.me/submissions/52aec85c-08da-4ed4-a66e-8ac1d477afa2

import Definitions.hex_0a.hex_87.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaA
import Definitions.hex_3a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RightDerivativeToL2
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_e4.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaC
import Theorems.hex_0c.hex_96.Thm_ReciprocityTheory_ChartRestriction_DS_tfRdiag_apply
import Theorems.hex_40.hex_07.Thm_ReciprocityTheory_ChartRestriction_DS_tfJ_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory Matrix
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) (g : Matrix (Fin n) (Fin n) ℂ) (v : tfL2n ε) :
    tfRdiag ε g (tfJ ε v) = tfJ ε (tfRdiag ε g v) :=
  vectorL2_ext fun c => by rw [tfRdiag_apply, tfJ_apply, tfJ_apply, tfRdiag_apply, map_smul]
end ReciprocityTheory.ChartRestriction.DS
