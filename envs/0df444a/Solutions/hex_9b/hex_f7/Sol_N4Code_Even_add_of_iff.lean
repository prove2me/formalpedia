-- Prove2me | solution 1 for N4Code.Even_add_of_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T05:00:30.736624+00:00
-- url     : https://prove2.me/submissions/99b652d1-1787-43ea-9437-f3a6cce54a25

import Definitions.hex_93.hex_c8.Def_N4Code_Reduction
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Definitions.hex_be.hex_f8.Def_N4Code_ClassI

set_option autoImplicit true
open N4Code
open scoped BigOperators
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {a b : ℕ} (h : Even a ↔ Even b) : Even (a + b) := by
  by_cases ha : Even a
  · exact Even.add ha (h.mp ha)
  · have hoa : Odd a := Nat.not_even_iff_odd.mp ha
    have hob : Odd b := Nat.not_even_iff_odd.mp (fun hb => ha (h.mpr hb))
    exact Odd.add_odd hoa hob
end N4Code
