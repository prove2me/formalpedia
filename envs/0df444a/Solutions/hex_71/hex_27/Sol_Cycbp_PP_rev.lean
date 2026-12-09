-- Prove2me | solution 1 for Cycbp.PP_rev
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:59:42.703369+00:00
-- url     : https://prove2.me/submissions/fb9258dc-b3e0-4ca1-b2c5-4049e30c7e0d

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound
import Theorems.hex_69.hex_e3.Thm_Cycbp_step_map
import Theorems.hex_a7.hex_c5.Thm_Cycbp_pathGraph_map_rev

namespace Cycbp

open SimpleGraph

universe u

variable {V : Type u}

theorem proc_succ (k : ℕ) (G : SimpleGraph V) (i : ℕ) :
    proc k G (i + 1) = step k (proc k G i) :=
  Function.iterate_succ_apply' _ _ _

end Cycbp

namespace Cycbp

open SimpleGraph

universe u v

variable {V : Type u} {W : Type v}

theorem proc_map (f : V ↪ W) (G : SimpleGraph V) (k i : ℕ) :
    proc k (G.map f) i = (proc k G i).map f := by
  induction i with
  | zero => rfl
  | succ i ih => rw [proc_succ, proc_succ, ih, step_map]

end Cycbp

open Cycbp
open SimpleGraph

theorem solution (k n i : ℕ) (x y : Fin n) :
    (PP k n i).Adj (Fin.rev x) (Fin.rev y) ↔ (PP k n i).Adj x y := by
  have h := proc_map (Fin.revPerm (n := n)).toEmbedding (pathGraph n) k i
  rw [pathGraph_map_rev] at h
  constructor
  · intro h'
    rw [PP, h, SimpleGraph.map_adj] at h'
    obtain ⟨a, c, hac, ha, hc⟩ := h'
    simp only [Equiv.toEmbedding_apply, Fin.revPerm_apply, Fin.rev_inj] at ha hc
    subst ha
    subst hc
    exact hac
  · intro h'
    rw [PP, h, SimpleGraph.map_adj]
    exact ⟨x, y, h', rfl, rfl⟩
