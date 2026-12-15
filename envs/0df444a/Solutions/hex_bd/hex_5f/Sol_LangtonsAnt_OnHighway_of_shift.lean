-- Prove2me | solution 1 for LangtonsAnt.OnHighway.of_shift
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:33:26.499652+00:00
-- url     : https://prove2.me/submissions/68d34861-70b5-4287-8083-22bccc891f6a

import Definitions.hex_9a.hex_42.Def_LangtonsAnt_Symmetry
import Theorems.hex_f3.hex_34.Thm_LangtonsAnt_run_shift

open LangtonsAnt in
theorem solution {σ : State} (v : Cell) (h : OnHighway (shift v σ)) : OnHighway σ := by
  obtain ⟨w, K, hx, hy, hK⟩ := h
  refine ⟨w, K, hx, hy, fun j => ?_⟩
  have key := hK j
  rw [run_shift, run_shift] at key
  have key' : (run (K + j + 104) σ).pos + v = (run (K + j) σ).pos + v + w := key
  apply Cell.ext
  · have := congrArg Cell.x key'
    simp at this
    simp
    omega
  · have := congrArg Cell.y key'
    simp at this
    simp
    omega
