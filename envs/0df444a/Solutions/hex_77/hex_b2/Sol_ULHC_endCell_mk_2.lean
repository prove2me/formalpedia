-- Prove2me | solution 2 for ULHC.endCell_mk
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:59:58.161329+00:00
-- url     : https://prove2.me/submissions/3af42fac-9889-45be-8c57-e272f7cb78a7

import Definitions.hex_0d.hex_ee.Def_ULHC_Reverse
import Definitions.hex_99.hex_12.Def_ULHC_ChainLinks
import Definitions.hex_b1.hex_d4.Def_ULHC_Complete
set_option autoImplicit true
open ULHC
open Finset
theorem solution (c : Pt) (s : Side) (k : ℕ) : endCell ⟨c, s, k + 2⟩ = cellJ c s (k + 1) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
