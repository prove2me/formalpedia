-- Prove2me | solution 1 for FMS1.maxRunningTime_cycleGraph
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T08:03:00.577405+00:00
-- url     : https://prove2.me/submissions/1dcdcbde-77d8-485f-bce4-e8fc56de6584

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
import Theorems.hex_cd.hex_92.Thm_FMS1_maxRunningTime_cycleGraph_odd5
import Theorems.hex_f6.hex_70.Thm_FMS1_maxRunningTime_cycleGraph_three
import Theorems.hex_b0.hex_15.Thm_FMS1_maxRunningTime_cycleGraph_even
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.GetD
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.Card

open FMS1
open SimpleGraph

/-- **Theorem 1.2** (thm:cycles, main.tex l.161–169). Let `k ≥ 3`. For sufficiently large `n ∈ ℕ`,
the maximum running time `M_{C_k}(n)` of the `C_k`-bootstrap process over all starting graphs on
`n` vertices equals `⌈log_{k-1}(n + k² - 4k + 2)⌉` if `k` is odd, and
`⌈log_{k-1}(2n + k² - 5k)⌉` if `k` is even.

Here `C_k` is `SimpleGraph.cycleGraph k`, "for sufficiently large `n`" means: there is `N`
(depending on `k`) such that the identity holds for all `n ≥ N`. The arithmetic inside the
logarithm is done in `ℝ` (no truncated subtraction), `log_{k-1}` is `Real.logb (k - 1)`, the
ceiling is `Int.ceil`, and the identity is an equation in `ℤ`. -/
theorem solution (k : ℕ) (hk : 3 ≤ k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (maxRunningTime (cycleGraph k) n : ℤ) =
        if Odd k then
          ⌈Real.logb ((k : ℝ) - 1) ((n : ℝ) + (k : ℝ) ^ 2 - 4 * (k : ℝ) + 2)⌉
        else
          ⌈Real.logb ((k : ℝ) - 1) (2 * (n : ℝ) + (k : ℝ) ^ 2 - 5 * (k : ℝ))⌉ := by
  by_cases hodd : Odd k
  · simp only [if_pos hodd]
    by_cases h3 : k = 3
    · subst h3
      exact maxRunningTime_cycleGraph_three
    · have h5 : 5 ≤ k := by
        obtain ⟨m, rfl⟩ := hodd
        omega
      exact maxRunningTime_cycleGraph_odd5 k hodd h5
  · simp only [if_neg hodd]
    exact maxRunningTime_cycleGraph_even k hk (Nat.not_odd_iff_even.mp hodd)
