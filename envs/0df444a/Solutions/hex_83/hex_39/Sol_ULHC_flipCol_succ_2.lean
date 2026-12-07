-- Prove2me | solution 2 for ULHC.flipCol_succ
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:49:18.539471+00:00
-- url     : https://prove2.me/submissions/a4d035db-3e94-4e39-a008-e997d8968709

import Definitions.hex_a8.hex_a6.Def_ULHC_Strip
import Definitions.hex_c2.hex_73.Def_ULHC_StripCount
import Theorems.hex_c8.hex_ea.Thm_ULHC_APair_flip

set_option autoImplicit true
open ULHC
open Finset Classical
variable {V : Finset Pt} {c : Pt} {s : Side}
theorem solution (F : Finset Edge) (n : ℕ) :
    flipCol F c s (n + 1) = flipCol (flip F (cellJ c s n)) c s n := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
