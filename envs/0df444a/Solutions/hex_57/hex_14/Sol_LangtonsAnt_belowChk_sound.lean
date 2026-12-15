-- Prove2me | solution 1 for LangtonsAnt.belowChk_sound
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:30:56.232531+00:00
-- url     : https://prove2.me/submissions/9d9f5bc0-22f3-4d5e-a49e-318e2277ad74

import Definitions.hex_27.hex_79.Def_LangtonsAnt_Checker

open LangtonsAnt in
theorem solution {d w : Drift} {r : Strip} {s : Int} (h : belowChk d w r s = true) :
    ∀ z, inStrip w r z = true → d.lvl.lev z < s := by
  intro z hz
  unfold belowChk at h
  cases hu : levUpper d w r with
  | none => simp [hu] at h
  | some u =>
    simp [hu] at h
    have h1 := levUpper_sound hu hz
    show d.lev z < s
    omega
