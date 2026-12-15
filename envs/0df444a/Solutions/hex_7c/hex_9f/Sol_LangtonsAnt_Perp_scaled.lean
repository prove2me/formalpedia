-- Prove2me | solution 1 for LangtonsAnt.Perp.scaled
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:31:03.345896+00:00
-- url     : https://prove2.me/submissions/a5baf2d1-42c8-43c6-9c3f-adb83d78cca7

import Definitions.hex_ff.hex_e9.Def_LangtonsAnt_Lanes

open LangtonsAnt in
theorem solution {L₁ L₂ : Leveling} (h : Perp L₁ L₂) {p q : Nat} (hp : 0 < p) (hq : 0 < q) :
    Perp (L₁.scaled p hp) (L₂.scaled q hq) where
  lev₁ := fun z => by
    show L₁.lev (z + Cell.nsmul q L₂.u) / p = L₁.lev z / p
    rw [h.lev₁_nsmul q z]
  lev₂ := fun z => by
    show L₂.lev (z + Cell.nsmul p L₁.u) / q = L₂.lev z / q
    rw [(⟨h.lev₂, h.lev₁⟩ : Perp L₂ L₁).lev₁_nsmul p z]
