-- Prove2me | solution 1 for Cycbp.runTime_le_one_of_card_four
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-11T15:37:13.414804+00:00
-- url     : https://prove2.me/submissions/979a1ce5-a855-4397-b47b-443e052f836b

import Definitions.hex_88.hex_46.Def_Cycbp_ChordBase
import Definitions.hex_ab.hex_1f.Def_FMS1_Even_RE
import Definitions.hex_cc.hex_fd.Def_FMS1_Even_Upper_NonBip_RepSum
import Theorems.hex_84.hex_d9.Thm_Cycbp_IsPathFn_hasKPath
import Theorems.hex_9a.hex_d6.Thm_Cycbp_exists_odd_walk_of_proc_adj
import Theorems.hex_34.hex_31.Thm_Cycbp_exists_foldWalk_of_odd_walk
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Data.Fintype.Card
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import Mathlib.Data.Finset.Card
import Mathlib.Combinatorics.SimpleGraph.Acyclic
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

/-- τ_k(G) ≤ t as soon as `G_t = G_{t+1}`. -/
theorem runTime_le {k : ℕ} {G : SimpleGraph V} {t : ℕ}
    (h : proc k G t = proc k G (t + 1)) : runTime k G ≤ t :=
  Nat.sInf_le h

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

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem adj_succ_of_hasKPath {k r : ℕ} {G : SimpleGraph V} {x y : V}
    (h : HasKPath (proc k G r) k x y) (hxy : x ≠ y) : (proc k G (r + 1)).Adj x y := by
  rw [proc_succ]
  exact Or.inr ⟨hxy, h⟩

end Cycbp

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u} {G : SimpleGraph V}

/-- The witness of one round: four vertices `x, p, q, y`, consecutive ones adjacent in `G_i`. -/
theorem adj_succ_of_four {i : ℕ} {x p q y : V} (h1 : (proc 4 G i).Adj x p)
    (h2 : (proc 4 G i).Adj p q) (h3 : (proc 4 G i).Adj q y) (hxq : x ≠ q) (hpy : p ≠ y)
    (hxy : x ≠ y) : (proc 4 G (i + 1)).Adj x y := by
  have hxp := (proc 4 G i).ne_of_adj h1
  have hpq := (proc 4 G i).ne_of_adj h2
  have hqy := (proc 4 G i).ne_of_adj h3
  let f : ℕ → V := fun t => if t = 0 then x else if t = 1 then p else if t = 2 then q else y
  have hf : IsPathFn (proc 4 G i) 4 f x y := by
    refine ⟨by norm_num, by simp [f], by simp [f], fun t ht => ?_, fun a b ha hb heq => ?_⟩
    · have ht3 : t < 3 := by omega
      interval_cases t <;> simpa [f]
    · interval_cases a <;> interval_cases b <;> simp_all [f, eq_comm]
  exact adj_succ_of_hasKPath hf.hasKPath hxy

end Cycbp

open Cycbp
open SimpleGraph
universe u

/-- **K4.2(b), `m = 4`.** Every graph on 4 vertices has `τ_4(G) ≤ 1`. -/
theorem solution {V : Type u} [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V = 4) : runTime 4 G ≤ 1 := by
  apply runTime_le
  refine le_antisymm (proc_mono 4 G (Nat.le_succ 1)) (fun x y h => ?_)
  have hxy := (proc 4 G 2).ne_of_adj h
  obtain ⟨w, hw⟩ := exists_odd_walk_of_proc_adj ⟨2, rfl⟩ G 2 x y h
  obtain ⟨u, L, c, hf, hcL, ⟨m, hm⟩, hL, rfl, rfl⟩ := exists_foldWalk_of_odd_walk G _ _ hxy w hw
  have hL13 : L = 1 ∨ L = 3 := by omega
  rcases hL13 with rfl | rfl
  · exact le_proc 4 G 1 (hf.walk 0 (by omega))
  · -- `L = 3`: the four positions carry four distinct vertices, a path on 4 vertices
    have h01 := hf.walk 0 (by omega)
    have h12 := hf.walk 1 (by omega)
    have h23 := hf.walk 2 (by omega)
    refine adj_succ_of_four (i := 0) h01 h12 h23 (fun e => ?_) (fun e => ?_) hxy
    · have := hf.sym 0 2 (by omega) (by omega) e
      omega
    · have := hf.sym 1 3 (by omega) (by omega) e
      omega
