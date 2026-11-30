-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.ph_lamT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:30:19.327302+00:00
-- url     : https://prove2.me/submissions/1ac5147c-d098-4e1a-a1cc-31af96e63c8a

import Definitions.hex_8e.hex_de.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_FdDefs
import Definitions.hex_51.hex_dd.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_ProdSubLtEqFactorial
import Theorems.hex_9d.hex_07.Thm_ReciprocityTheory_ChartRestriction_DS_sCoef_lamT
import Theorems.hex_5d.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_sCoef_zero_of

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
theorem _root_.solution (lam : Fin n → ℝ) (t : ℕ) (X : Matrix (Fin n) (Fin n) ℂ) :
    Ph (lamT lam t) X = Ph lam X + (t : ℝ) * Ph (0 : Fin n → ℝ) X := by
  unfold Ph
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun i hi => ?_)
  have hi' : i + 1 < n := by
    have := Finset.mem_range.mp hi
    omega
  rw [sCoef_lamT lam t hi', sCoef_zero_of i hi']
  ring
end ReciprocityTheory.ChartRestriction.DS
