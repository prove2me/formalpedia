-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.G2.fdU_c_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-30T16:53:31.438151+00:00
-- url     : https://prove2.me/submissions/090645e8-8581-4e89-a483-6b7248a9f335

import Definitions.hex_95.hex_a6.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_HsEighthLeOfSmall
import Definitions.hex_9e.hex_bb.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_FormalDegreeG2_ProdSubLtEqFactorial
import Definitions.hex_5d.hex_81.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_JacBound
import Definitions.hex_70.hex_c7.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_FormalDegree_PBridge
import Definitions.hex_8b.hex_25.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_StdGap
import Definitions.hex_c5.hex_03.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_AnyDec
import Definitions.hex_9f.hex_ff.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_DataGenSubIrred
import Definitions.hex_5c.hex_86.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_ExistenceG2_HasGelfandCharSigLam
import Definitions.hex_82.hex_16.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_ExceptionalGroupG2_FormalDegreeG2_FdUpperB
import Theorems.hex_a1.hex_91.Thm_ReciprocityTheory_ChartRestriction_DS_G2_one_le_q0_of_coord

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
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.G2
open ReciprocityTheory.ChartRestriction.DS.S7
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.G2
theorem _root_.solution {ε : Fin n → Bool} (ab : PCoord ε) :
    0 < Real.sqrt ((16 * n * q0 ε + 1 : ℕ) : ℝ) / Real.sqrt (2 * (q0 ε : ℝ)) / 8 -
      |(n : ℝ) - 1| * Real.sqrt (2 * (q0 ε : ℝ)) / Real.sqrt ((16 * n * q0 ε + 1 : ℕ) : ℝ) := by
  have hq : (1 : ℝ) ≤ q0 ε := by exact_mod_cast one_le_q0_of_coord ab
  have hn : (1 : ℝ) ≤ n := by
    have := ab.1.1.pos
    exact_mod_cast this
  set k := Real.sqrt (2 * (q0 ε : ℝ)) with hk
  set X := Real.sqrt ((16 * n * q0 ε + 1 : ℕ) : ℝ) with hX
  have hk0 : 0 < k := Real.sqrt_pos.mpr (by linarith)
  have hX0 : 0 < X := Real.sqrt_pos.mpr (by positivity)
  have hk2 : k ^ 2 = 2 * (q0 ε : ℝ) := Real.sq_sqrt (by linarith)
  have hX2 : X ^ 2 = ((16 * n * q0 ε + 1 : ℕ) : ℝ) := Real.sq_sqrt (by positivity)
  have habs : |(n : ℝ) - 1| = (n : ℝ) - 1 := abs_of_nonneg (by linarith)
  have e : X / k / 8 - |(n : ℝ) - 1| * k / X = (X ^ 2 - 8 * ((n : ℝ) - 1) * k ^ 2) / (8 * k * X) := by
    rw [habs]; field_simp
  rw [e]
  apply div_pos _ (by positivity)
  rw [hX2, hk2]
  push_cast
  nlinarith
end ReciprocityTheory.ChartRestriction.DS.G2
