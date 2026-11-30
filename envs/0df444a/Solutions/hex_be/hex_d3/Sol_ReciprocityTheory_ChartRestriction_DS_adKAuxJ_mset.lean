-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.adKAuxJ_mset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:45:29.68202+00:00
-- url     : https://prove2.me/submissions/6cc0d645-23ea-44da-83cd-a02477054ad8

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_31.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_AdKMeasurePreserving
import Theorems.hex_bf.hex_c1.Thm_ReciprocityTheory_ChartRestriction_DS_adKAuxJ_pos
import Theorems.hex_9f.hex_38.Thm_ReciprocityTheory_ChartRestriction_DS_adKAuxJ_sq
import Theorems.hex_a4.hex_bd.Thm_ReciprocityTheory_ChartRestriction_DS_adKAux_prod_mset

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix MeasureTheory
open scoped InnerProductSpace
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (x y : Fin n → ℝ) (h : univ.val.map x = univ.val.map y) : adjointCompactJacobianFactor x = adjointCompactJacobianFactor y := by
  have h2 : adjointCompactJacobianFactor x ^ 2 = adjointCompactJacobianFactor y ^ 2 := by
    rw [adKAuxJ_sq, adKAuxJ_sq, adKAux_prod_mset, adKAux_prod_mset, h]
  exact (pow_left_inj₀ (adKAuxJ_pos x).le (adKAuxJ_pos y).le two_ne_zero).mp h2
end ReciprocityTheory.ChartRestriction.DS
