-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.fdU_integrable_exp_norm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:33:53.197819+00:00
-- url     : https://prove2.me/submissions/3ac0baac-8658-4366-a7e3-b78680e9999b

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_9f.hex_95.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdUpperA
import Theorems.hex_5f.hex_87.Thm_ReciprocityTheory_ChartRestriction_DS_fdU_integral_exp_norm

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
theorem _root_.solution {c : ℝ} (hc : 0 < c) : Integrable (fun x : ℂ => Real.exp (-c * ‖x‖)) := by
  apply Integrable.of_integral_ne_zero
  rw [fdU_integral_exp_norm hc]
  exact (mul_pos (mul_pos Real.pi_pos (Real.rpow_pos_of_pos hc _))
    (Real.Gamma_pos_of_pos (by norm_num))).ne'
end ReciprocityTheory.ChartRestriction.DS
