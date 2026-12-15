-- Prove2me | solution 1 for LangtonsAnt.firstAt_cons
-- status  : ACCEPTED   (prove)
-- author  : @ZukSkyWalker
-- created : 2026-12-15T07:34:52.496574+00:00
-- url     : https://prove2.me/submissions/6055f814-c682-47e3-b27f-0c996b8c85e4

import Definitions.hex_d8.hex_01.Def_LangtonsAnt_ChainClosure
import Theorems.hex_3d.hex_84.Thm_LangtonsAnt_pos_cons

open LangtonsAnt in
theorem solution {z : Cell} {ζ : List Cell} {t : Nat} (hpos : (run t (ofCells ζ)).pos = z)
    (h : ∀ s, s < t → (run s (ofCells ζ)).pos ≠ z) : FirstAt (z :: ζ) t :=
  ⟨by rw [pos_cons h t (Nat.le_refl t)]; exact hpos,
   fun s hs => by rw [pos_cons h s (by omega)]; exact h s hs⟩
