-- Prove2me | solution 1 for Cycbp.pathGraph_map_rev
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:59:20.037726+00:00
-- url     : https://prove2.me/submissions/d4f08c2c-aea6-4807-842a-b185f6c31ca4

import Definitions.hex_e0.hex_f0.Def_Cycbp_PathRound

open Cycbp
open SimpleGraph

theorem solution (n : ℕ) :
    (pathGraph n).map (Fin.revPerm (n := n)).toEmbedding = pathGraph n := by
  ext u v
  rw [SimpleGraph.map_adj, pathGraph_adj]
  have := u.isLt
  have := v.isLt
  constructor
  · rintro ⟨a, c, h, rfl, rfl⟩
    rw [pathGraph_adj] at h
    have := a.isLt
    have := c.isLt
    simp only [Equiv.toEmbedding_apply, Fin.revPerm_apply, Fin.val_rev]
    omega
  · intro h
    refine ⟨Fin.rev u, Fin.rev v, ?_, by simp, by simp⟩
    rw [pathGraph_adj]
    simp only [Fin.val_rev]
    omega
