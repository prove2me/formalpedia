-- Prove2me | solution 1 for LangtonsAnt.perp_of_dot
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:58.590746+00:00
-- url     : https://prove2.me/submissions/1ae52459-51ee-49d0-8d76-4505507e3e1a

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker

open LangtonsAnt in
theorem solution {d1 d2 : Drift} (h : d1.e1 * d2.e1 + d1.e2 * d2.e2 = 0) : Perp d1.lvl d2.lvl := by
  constructor
  · intro z
    show d1.lev (z + d2.vec) = d1.lev z
    cases d1 <;> cases d2 <;> simp [Drift.lev, Drift.vec, Drift.e1, Drift.e2] at h ⊢ <;> omega
  · intro z
    show d2.lev (z + d1.vec) = d2.lev z
    cases d1 <;> cases d2 <;> simp [Drift.lev, Drift.vec, Drift.e1, Drift.e2] at h ⊢ <;> omega
