-- Prove2me | solution 2 for ActuarialValuation.ipFold_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T04:47:09.812839+00:00
-- url     : https://prove2.me/submissions/b1570f22-cc12-4639-8780-5e8a0a8ff650

import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Definitions.hex_08.hex_43.Def_actuarial_ipPoint
import Definitions.hex_95.hex_df.Def_actuarial_ipFold
open ActuarialValuation
set_option maxHeartbeats 120000
theorem solution (f : ℕ → ℝ) (k : ℕ) : ipFold f 0 k=ipPoint k := by
  try intros
  first | rfl | trivial | simp | (ext; simp) | omega | norm_num | simp_all
