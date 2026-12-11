-- Prove2me | solution 1 for Cycbp.main_even_logb
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:22:53.215918+00:00
-- url     : https://prove2.me/submissions/6b25710d-5da9-4eda-a55d-3e1478c1ed07

import Definitions.hex_41.hex_e0.Def_FMS1_MaxRunningTime
import Definitions.hex_01.hex_09.Def_Cycbp_Extract
import Definitions.hex_fc.hex_47.Def_Cycbp_Far
import Definitions.hex_e6.hex_c7.Def_Cycbp_LemmaC
import Definitions.hex_2b.hex_10.Def_FMS1_StepBridge
import Definitions.hex_f9.hex_7e.Def_FMS1_Even_Lower_StepOdd
import Definitions.hex_bd.hex_df.Def_FMS1_Even_Lower_Present
import Definitions.hex_6a.hex_7c.Def_FMS1_Even_Lower_Ell
import Definitions.hex_cc.hex_fd.Def_FMS1_Even_Upper_NonBip_RepSum
import Definitions.hex_64.hex_f2.Def_FMS1_Even_Upper_NonBip_MidPath
import Theorems.hex_e0.hex_b0.Thm_Cycbp_main_even
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.GetD
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Acyclic
import Mathlib.Tactic.IntervalCases

namespace Cycbp

/-- For `4 ≤ k` and `2 ≤ n` the truncated argument of `rE` is the integer `2n + k² − 5k`. -/
theorem rE_arg_cast {n k : ℕ} (hk : 4 ≤ k) (hn : 2 ≤ n) :
    ((2 * n + k ^ 2 - 5 * k : ℕ) : ℤ) = 2 * (n : ℤ) + (k : ℤ) ^ 2 - 5 * (k : ℤ) := by
  have h : 5 * k ≤ 2 * n + k ^ 2 := by nlinarith
  push_cast [h]
  ring

end Cycbp

open Cycbp
open SimpleGraph

/-- **The even formula**, real-logarithm form. -/
theorem solution (k n : ℕ) (heven : Even k) (hk : 6 ≤ k) (hkn : k ≤ n) :
    maxRunTime k n =
      max (k / 2 + 1) ⌈Real.logb ((k : ℝ) - 1) (2 * (n : ℝ) + (k : ℝ) ^ 2 - 5 * (k : ℝ))⌉₊ := by
  rw [main_even k n heven hk hkn]
  congr 1
  have hR : ((2 * n + k ^ 2 - 5 * k : ℕ) : ℝ) = 2 * (n : ℝ) + (k : ℝ) ^ 2 - 5 * (k : ℝ) := by
    have hZ := rE_arg_cast (n := n) (k := k) (by omega) (by omega)
    have := congrArg (fun z : ℤ => (z : ℝ)) hZ
    push_cast at this
    exact_mod_cast this
  have hB : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [← hR, ← hB, Real.natCeil_logb_natCast]
  rfl
