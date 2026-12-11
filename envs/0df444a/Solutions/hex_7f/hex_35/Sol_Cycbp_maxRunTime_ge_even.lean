-- Prove2me | solution 1 for Cycbp.maxRunTime_ge_even
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T12:16:19.076542+00:00
-- url     : https://prove2.me/submissions/ae058ed4-5e61-4d11-9dad-d7d656cc355e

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
import Theorems.hex_de.hex_a1.Thm_Cycbp_maxRunTime_ge_half
import Theorems.hex_ca.hex_d8.Thm_Cycbp_exists_rE_le_runTime_even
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

open SimpleGraph

universe u

variable {V : Type u}

theorem runTime_le_maxRunTime (k : ℕ) {n : ℕ} (G : SimpleGraph (Fin n)) :
    runTime k G ≤ maxRunTime k n :=
  Finset.le_sup (f := fun G : SimpleGraph (Fin n) => runTime k G) (Finset.mem_univ G)

end Cycbp

open Cycbp
open SimpleGraph

/-- **Lower half**, every even `k ≥ 6`: `max(k/2 + 1, r(n,k)) ≤ M_{C_k}(n)` for `n ≥ k`. -/
theorem solution {k n : ℕ} (hk : 6 ≤ k) (heven : Even k) (hkn : k ≤ n) :
    max (k / 2 + 1) (rE n k) ≤ maxRunTime k n := by
  have hke : k % 2 = 0 := Nat.even_iff.mp heven
  have h1 := maxRunTime_ge_half hk hke hkn
  refine max_le h1 ?_
  by_cases hr : 5 ≤ rE n k
  · obtain ⟨G, hG⟩ := exists_rE_le_runTime_even hk heven hkn hr
    exact hG.trans (runTime_le_maxRunTime k G)
  · omega
