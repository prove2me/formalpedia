-- Prove2me | solution 1 for LangtonsAnt.Bnd.next
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:30.235014+00:00
-- url     : https://prove2.me/submissions/0d8c7d02-9691-4ba0-afe5-9bd14ec3d13c

import Definitions.hex_23.hex_36.Def_LangtonsAnt_Fast

open LangtonsAnt in
theorem solution {b : Bound} {σ : State} (h : Bnd b σ) : Bnd (b.incl σ.pos 0) (step σ) := by
  intro z hz d
  by_cases e : z = σ.pos
  · have h2 := b.lev_le_incl σ.pos 0 d
    rw [e]
    omega
  · have hc : (step σ).col z = σ.col z := by rw [step_col, if_neg e]
    rw [hc] at hz
    have h1 := h z hz d
    have h2 := b.le_incl σ.pos 0 d
    omega
