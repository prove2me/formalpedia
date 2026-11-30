-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.jac_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:55:08.115142+00:00
-- url     : https://prove2.me/submissions/5211bcfc-1fb0-4566-a85e-43258de999b9

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_31.hex_5c.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_AdKMeasurePreserving
import Theorems.hex_ae.hex_fd.Thm_ReciprocityTheory_ChartRestriction_DS_adKAux_shc_neg
import Theorems.hex_be.hex_d3.Thm_ReciprocityTheory_ChartRestriction_DS_adKAuxJ_mset
import Theorems.hex_b6.hex_da.Thm_ReciprocityTheory_ChartRestriction_DS_adKAux_pev_neg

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
theorem _root_.solution {ε : Fin n → Bool} (z : PCoord ε → ℂ) : Jac (-z) = Jac z := by
  show adjointCompactJacobianFactor (pev (-z)) = adjointCompactJacobianFactor (pev z)
  rw [adKAuxJ_mset (pev (-z)) (fun a => -pev z a) (adKAux_pev_neg z)]
  unfold adjointCompactJacobianFactor
  refine Finset.prod_congr rfl fun a _ => Finset.prod_congr rfl fun b _ => ?_
  rw [show -pev z a - -pev z b = -(pev z a - pev z b) by ring, adKAux_shc_neg]
end ReciprocityTheory.ChartRestriction.DS
