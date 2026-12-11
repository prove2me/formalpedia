-- Prove2me | solution 1 for Cycbp.adj_of_oddWalk_four
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:35:06.123427+00:00
-- url     : https://prove2.me/submissions/d4d725bf-0b80-4121-b914-bd340dd08e36

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase
import Definitions.hex_cc.hex_fd.Def_FMS1_Even_Upper_NonBip_RepSum
import Theorems.hex_02.hex_58.Thm_Cycbp_k41_four
import Theorems.hex_34.hex_31.Thm_Cycbp_exists_foldWalk_of_odd_walk
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

theorem le_step (k : ℕ) (G : SimpleGraph V) : G ≤ step k G :=
  fun _ _ h => Or.inl h

theorem proc_mono (k : ℕ) (G : SimpleGraph V) : Monotone (proc k G) :=
  monotone_nat_of_le_succ fun i => by rw [proc_succ]; exact le_step k _

end Cycbp

namespace Cycbp

set_option linter.unusedSimpArgs false

open SimpleGraph

universe u

section Mono

variable {V : Type u}

theorem le_proc (k : ℕ) (G : SimpleGraph V) (i : ℕ) : G ≤ proc k G i :=
  proc_mono k G (Nat.zero_le i)

end Mono

namespace Blk

end Blk

end Cycbp

open Cycbp
open SimpleGraph
universe u

/-- **Odd pairs are joined by round `⌈log₃(2m - 4)⌉`.** In a graph on `m` vertices, two distinct
vertices joined by a walk with an odd number of edges are adjacent in `G_i` whenever
`2m - 4 ≤ 3^i`. -/
theorem solution {V : Type u} [Fintype V] (G : SimpleGraph V) (x y : V) (hxy : x ≠ y)
    (w : G.Walk x y) (hw : Odd w.length) (i : ℕ) (hi : 2 * Fintype.card V - 4 ≤ 3 ^ i) :
    (proc 4 G i).Adj x y := by
  obtain ⟨u, L, c, hf, hcL, hodd, hL, rfl, rfl⟩ := exists_foldWalk_of_odd_walk G x y hxy w hw
  rcases hL with rfl | hL
  · exact le_proc 4 G i (hf.walk 0 (by omega))
  · have hp : 3 ^ i % 2 = 1 := by rw [Nat.pow_mod]; norm_num
    obtain ⟨m, hm⟩ := hodd
    exact (k41_four G i).1 u L c hf hcL ⟨m, hm⟩ hxy (by omega)
