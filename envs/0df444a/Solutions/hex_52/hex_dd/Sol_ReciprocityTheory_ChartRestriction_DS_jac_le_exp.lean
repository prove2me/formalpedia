-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.jac_le_exp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:48:27.44881+00:00
-- url     : https://prove2.me/submissions/f647cd60-82ea-4304-9066-4a16a0be4ba7

import Definitions.hex_47.hex_ed.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacobianLeExp
import Definitions.hex_5d.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacBound
import Theorems.hex_f4.hex_dd.Thm_ReciprocityTheory_ChartRestriction_DS_jac_ge_one
import Theorems.hex_5a.hex_85.Thm_ReciprocityTheory_ChartRestriction_DS_log_jac_le_rho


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
theorem _root_.solution {ε : Fin n → Bool} (z : PCoord ε → ℂ) :
    Jac z ≤ Real.exp (((n : ℝ) - 1) * Real.sqrt (2 * (q0 ε : ℝ)) * Real.sqrt (hs (pmat z))) := by
  have hpos : 0 < Jac z := lt_of_lt_of_le one_pos (jac_ge_one z)
  have h := log_jac_le_rho z
  rw [rhoP, ← mul_assoc] at h
  calc Jac z = Real.exp (Real.log (Jac z)) := (Real.exp_log hpos).symm
    _ ≤ _ := Real.exp_le_exp.mpr h
end ReciprocityTheory.ChartRestriction.DS
