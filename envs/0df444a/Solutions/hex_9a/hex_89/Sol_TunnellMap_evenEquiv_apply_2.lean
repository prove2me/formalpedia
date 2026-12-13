-- Prove2me | solution 2 for TunnellMap.evenEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T09:58:01.21521+00:00
-- url     : https://prove2.me/submissions/94fdd622-9138-4e12-bcad-5ef89febd1ea

import Mathlib
import Definitions.hex_76.hex_4e.Def_TunnellMap_Basic
set_option autoImplicit true
open TunnellMap
theorem solution (n : ℤ) (p : BEvenParam n) :
    (evenEquiv n p).1 = ⟨p.x, p.y, p.w⟩ := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold evenEquiv; try unfold p.x; try unfold p.y; first | rfl | simp_all | ring | omega | grind | aesop)
