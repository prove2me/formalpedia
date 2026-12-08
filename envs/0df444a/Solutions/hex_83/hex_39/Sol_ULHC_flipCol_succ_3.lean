-- Prove2me | solution 3 for ULHC.flipCol_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T14:04:35.122843+00:00
-- url     : https://prove2.me/submissions/8e64758c-fc84-440e-942f-f9fe77c7ded9

import Definitions.hex_a8.hex_a6.Def_ULHC_Strip
import Definitions.hex_c2.hex_73.Def_ULHC_StripCount
import Theorems.hex_c8.hex_ea.Thm_ULHC_APair_flip

set_option autoImplicit true
open ULHC
open Finset Classical
variable {V : Finset Pt} {c : Pt} {s : Side}
theorem solution (F : Finset Edge) (n : ℕ) :
    flipCol F c s (n + 1) = flipCol (flip F (cellJ c s n)) c s n := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold flipCol; try unfold flip; try unfold cellJ; first | rfl | omega | ring | norm_num | simp_all | grind)
