-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.tform_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:11:14.060944+00:00
-- url     : https://prove2.me/submissions/ec8ae545-84b6-4a12-9879-3e2028f81281

import Definitions.hex_68.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_CFPrimeB
import Definitions.hex_8c.hex_29.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_LowFock
import Definitions.hex_7e.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_TensorRepresentations_CARUnit
import Definitions.hex_c2.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_DiscreteSeriesExistence_SchSharpA
import Theorems.hex_f2.hex_21.Thm_ReciprocityTheory_ChartRestriction_DS_tform_conj
import Theorems.hex_37.hex_27.Thm_ReciprocityTheory_ChartRestriction_DS_tform_add_left
import Theorems.hex_9a.hex_f5.Thm_ReciprocityTheory_ChartRestriction_DS_tform_add_right
import Theorems.hex_3b.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_tform_dOp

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
theorem _root_.solution {ε : Fin n → Bool} {E : Fin n → Fin n → Module.End ℂ M} (hU : IsInfUnitary ε E)
    (y y' : TensorProduct ℂ M (Fock n)) :
    tform ((dOp ε (eT E) cpT + dOp' ε (eT E) cmT) y) y' =
      tform y ((dOp ε (eT E) cpT + dOp' ε (eT E) cmT) y') := by
  have h' : tform (dOp' ε (eT E) cmT y) y' = tform y (dOp ε (eT E) cpT y') := by
    rw [← tform_conj y' (dOp' ε (eT E) cmT y), ← tform_dOp hU, tform_conj]
  rw [LinearMap.add_apply, LinearMap.add_apply, tform_add_left, tform_add_right, tform_dOp hU, h', add_comm]
end ReciprocityTheory.ChartRestriction.DS
