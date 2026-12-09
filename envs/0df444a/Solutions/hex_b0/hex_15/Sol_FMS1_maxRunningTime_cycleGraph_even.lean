-- Prove2me | solution 1 for FMS1.maxRunningTime_cycleGraph_even
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T07:51:48.100535+00:00
-- url     : https://prove2.me/submissions/bc31f61f-282b-42cc-9e9a-1b942e17bd39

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
import Theorems.hex_c8.hex_96.Thm_FMS1_maxRunningTime_cycleGraph_eq_maxRunTime
import Theorems.hex_86.hex_aa.Thm_Cycbp_exists_rE_le_runTime
import Theorems.hex_25.hex_d2.Thm_Cycbp_runTime_le_rE
import Theorems.hex_7f.hex_1e.Thm_Cycbp_rE_eq_ceil_logb
import Mathlib.Combinatorics.SimpleGraph.CycleGraph
import Mathlib.Tactic.LinearCombination
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.List.GetD
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem runTime_le_maxRunTime (k : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) :
    runTime k G ≤ maxRunTime k n :=
  Finset.le_sup (f := fun G : SimpleGraph (Fin n) => runTime k G) (Finset.mem_univ G)

end Cycbp

open FMS1
open SimpleGraph

/-- Theorem 1.2, even `k ≥ 4`: for large `n`, `M_{C_k}(n) = ⌈log_{k-1}(2n + k² - 5k)⌉`. -/
theorem solution (k : ℕ) (hk : 3 ≤ k) (heven : Even k) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (maxRunningTime (cycleGraph k) n : ℤ) =
        ⌈Real.logb ((k : ℝ) - 1) (2 * (n : ℝ) + (k : ℝ) ^ 2 - 5 * (k : ℝ))⌉ := by
  have hk4 : 4 ≤ k := by
    obtain ⟨r, hr⟩ := heven
    omega
  obtain ⟨N₁, hN₁⟩ := Cycbp.exists_rE_le_runTime k hk4 heven
  obtain ⟨N₂, hN₂⟩ := Cycbp.runTime_le_rE k hk4 heven
  refine ⟨max (max N₁ N₂) 3, fun n hn => ?_⟩
  have h1 : N₁ ≤ n := by omega
  have h2 : N₂ ≤ n := by omega
  have h3 : 3 ≤ n := by omega
  have hmax : Cycbp.maxRunTime k n = Cycbp.rE n k := by
    apply le_antisymm
    · exact Finset.sup_le fun G _ => hN₂ n h2 G
    · obtain ⟨G, hG⟩ := hN₁ n h1
      exact hG.trans (Cycbp.runTime_le_maxRunTime k G)
  rw [maxRunningTime_cycleGraph_eq_maxRunTime k hk n, hmax]
  exact Cycbp.rE_eq_ceil_logb k n hk4 h3
