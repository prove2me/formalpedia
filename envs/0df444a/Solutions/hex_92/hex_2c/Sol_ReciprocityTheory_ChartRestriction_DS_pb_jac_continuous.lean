-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.pb_jac_continuous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:49:27.033893+00:00
-- url     : https://prove2.me/submissions/5bbff145-371b-4c09-bbc0-bd493561a501

import Definitions.hex_8a.hex_c6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_TraceMulSelfEqSumEigenvaluesSq
import Definitions.hex_a8.hex_c4.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PolarBasicA
import Theorems.hex_db.hex_13.Thm_ReciprocityTheory_ChartRestriction_DS_pairfun_continuous
import Theorems.hex_ea.hex_21.Thm_ReciprocityTheory_ChartRestriction_DS_pb_shc_continuous
import Theorems.hex_32.hex_3c.Thm_ReciprocityTheory_ChartRestriction_DS_pb_shc_pos
import Theorems.hex_3b.hex_7a.Thm_ReciprocityTheory_ChartRestriction_DS_pb_jac_eq_exp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset Matrix Filter Topology
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS
theorem _root_.solution (ε : Fin n → Bool) : Continuous (fun z : PCoord ε → ℂ => Jac z) := by
  have h : (fun z : PCoord ε → ℂ => Jac z) =
      fun z => Real.exp ((∑ a, ∑ b, Real.log (shc (pev z a - pev z b))) / 2) := funext pb_jac_eq_exp
  rw [h]
  exact Real.continuous_exp.comp ((pairfun_continuous ε _
    (pb_shc_continuous.log fun u => (pb_shc_pos u).ne')).div_const 2)
end ReciprocityTheory.ChartRestriction.DS
