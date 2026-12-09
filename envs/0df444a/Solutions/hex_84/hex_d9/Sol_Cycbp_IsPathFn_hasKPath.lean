-- Prove2me | solution 1 for Cycbp.IsPathFn.hasKPath
-- status  : ACCEPTED   (prove)
-- author  : @Alejandro Lizardi
-- created : 2026-12-09T05:53:30.221171+00:00
-- url     : https://prove2.me/submissions/d3a7eb6c-4a40-4a10-b49a-294ba9e318a9

import Definitions.hex_07.hex_0e.Def_Cycbp_PathFn
import Theorems.hex_2f.hex_3f.Thm_Cycbp_exists_walk_fn

namespace Cycbp.IsPathFn
end Cycbp.IsPathFn
open Cycbp
open SimpleGraph
universe u
variable {V : Type u} {G : SimpleGraph V}

open Cycbp.IsPathFn in
theorem solution {k : ℕ} {f : ℕ → V} {x y : V} (h : IsPathFn G k f x y) :
    HasKPath G k x y := by
  obtain ⟨p, hp⟩ := exists_walk_fn (G := G) f (k - 1) 0 (fun t ht => by
    simpa using h.adj t (by omega))
  have hnd : p.support.Nodup := by
    rw [hp]
    refine List.Nodup.map_on ?_ List.nodup_range
    intro a ha b hb e
    simp only [List.mem_range] at ha hb
    have := h.pos
    exact h.inj a b (by omega) (by omega) (by simpa using e)
  have hlen : p.length + 1 = k := by
    rw [← Walk.length_support, hp]
    simp only [List.length_map, List.length_range]
    have := h.pos
    omega
  refine ⟨p.copy h.start (by rw [← h.stop]; congr 1; omega), ?_, ?_⟩
  · rw [Walk.isPath_copy, Walk.isPath_def]
    exact hnd
  · simpa using hlen
