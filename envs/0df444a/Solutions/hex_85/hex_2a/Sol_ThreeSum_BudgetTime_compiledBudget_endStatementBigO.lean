-- Prove2me | solution 1 for ThreeSum.BudgetTime.compiledBudget_endStatementBigO
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T12:21:51.782264+00:00
-- url     : https://prove2.me/submissions/14fdbf53-5164-4d7c-8f63-7d29e306785d

import Definitions.hex_4f.hex_7d.Def_Submission_ThreeSum_UniformStageBounds
import Definitions.hex_df.hex_b3.Def_Submission_EndStatement
import Definitions.hex_18.hex_00.Def_Submission_ThreeSum_BudgetTime
import Theorems.hex_49.hex_c0.Thm_ThreeSum_BudgetTime_endStatementBigO_of_eventually_le_rpow
import Theorems.hex_98.hex_87.Thm_ThreeSum_BudgetTime_compiledBudget_eventually_target
import Theorems.hex_17.hex_6e.Thm_ThreeSum_HashFamily_hashMap_apply
import Theorems.hex_3b.hex_ee.Thm_ThreeSum_LayerCounts_mem_edgeSet
import Theorems.hex_56.hex_53.Thm_ThreeSum_LayerCounts_mem_vertices
import Theorems.hex_1e.hex_74.Thm_ThreeSum_Switch_mem_candidates
attribute [local simp] ThreeSum.HashFamily.hashMap_apply
attribute [local simp] ThreeSum.LayerCounts.mem_edgeSet
attribute [local simp] ThreeSum.LayerCounts.mem_vertices
attribute [local simp] ThreeSum.Switch.mem_candidates



set_option autoImplicit false
open ThreeSum ThreeSum.BudgetTime
open Filter Real ThreeSum.Parameters ThreeSum.StageBounds
  ThreeSum.UniformStageBounds
open scoped Topology
set_option maxHeartbeats 400000
namespace ThreeSum.BudgetTime
theorem _root_.solution (a b C k : ℕ) :
    EndStatement.BigO (compiledBudget a b C k) (981 / 500) := by
  apply endStatementBigO_of_eventually_le_rpow (by norm_num)
  simpa [targetExponent] using compiledBudget_eventually_target a b C k
end ThreeSum.BudgetTime
