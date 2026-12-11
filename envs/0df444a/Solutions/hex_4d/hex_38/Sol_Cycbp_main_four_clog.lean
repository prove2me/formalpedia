-- Prove2me | solution 1 for Cycbp.main_four_clog
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:39:51.78888+00:00
-- url     : https://prove2.me/submissions/ea9a030f-2969-405e-8494-c2853808c7d5

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase
import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC
import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Definitions.hex_f9.hex_7e.Def_FMS1_Even_Lower_StepOdd
import Definitions.hex_bd.hex_df.Def_FMS1_Even_Lower_Present
import Definitions.hex_cc.hex_fd.Def_FMS1_Even_Upper_NonBip_RepSum
import Theorems.hex_85.hex_a3.Thm_Cycbp_main_four
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.SpecialFunctions.Log.Base

namespace Cycbp

open SimpleGraph

universe u

theorem rE_four (n : ℕ) : rE n 4 = Nat.clog 3 (2 * n - 4) := by
  unfold rE
  norm_num
  rw [show 2 * n + 16 - 20 = 2 * n - 4 by omega]

end Cycbp

open Cycbp
open SimpleGraph

/-- **`M_{C_4}(n)` for `n ≥ 5`**: `M_{C_4}(n) = ⌈log₃(2n - 4)⌉` (as `Nat.clog`). -/
theorem solution (n : ℕ) (hn : 5 ≤ n) : maxRunTime 4 n = Nat.clog 3 (2 * n - 4) := by
  rw [main_four n hn, rE_four]
