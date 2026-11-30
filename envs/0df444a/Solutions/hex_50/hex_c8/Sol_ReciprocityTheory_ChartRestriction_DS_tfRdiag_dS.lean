-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.tfRdiag_dS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-30T16:56:50.74868+00:00
-- url     : https://prove2.me/submissions/6a6a9b05-5b44-4504-8205-ad7cb19acc4c

import Definitions.hex_0a.hex_87.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaA
import Definitions.hex_3a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RightDerivativeToL2
import Definitions.hex_ab.hex_f3.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_RregRep
import Definitions.hex_e4.hex_79.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_TraceFormulaC
import Theorems.hex_ac.hex_2e.Thm_ReciprocityTheory_ChartRestriction_DS_tfRdiag_hasDerivAt
import Theorems.hex_46.hex_ad.Thm_ReciprocityTheory_ChartRestriction_DS_IsSmoothVecU_dS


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
theorem _root_.solution {ε : Fin n → Bool} {v : tfL2n ε} (hv : ∀ c, v c ∈ smD ε (rreg ε))
    {X : Matrix (Fin n) (Fin n) ℂ} (hX : inG ε X) (c : Fin n) :
    dS (tfRdiag ε) X v c = dS (rreg ε) X (v c) := by
  have h := (tfRdiag_hasDerivAt hv hX).deriv
  have h2 := congrArg (fun w : tfL2n ε => w c) h
  exact h2
end ReciprocityTheory.ChartRestriction.DS
