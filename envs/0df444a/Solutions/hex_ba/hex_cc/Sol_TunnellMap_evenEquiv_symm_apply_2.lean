-- Prove2me | solution 2 for TunnellMap.evenEquiv_symm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:07.437662+00:00
-- url     : https://prove2.me/submissions/415b9902-9684-4038-9587-5a998d0faa09

import Mathlib
import Definitions.hex_76.hex_4e.Def_TunnellMap_Basic
set_option autoImplicit true
open TunnellMap
theorem solution (n : ℤ) (p : ARep n) :
    (evenEquiv n).symm p = aToEven p := by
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
  | (try unfold evenEquiv; try unfold symm; try unfold aToEven; first | rfl | simp_all | ring | omega | grind | aesop)
