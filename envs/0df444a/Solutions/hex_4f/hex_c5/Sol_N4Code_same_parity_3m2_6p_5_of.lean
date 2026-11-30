-- Prove2me | solution 1 for N4Code.same_parity_3m2_6p_5_of
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:42:57.54497+00:00
-- url     : https://prove2.me/submissions/946be01b-8044-44fe-bdd2-6bf4ae9a0259

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear
import Theorems.hex_f8.hex_93.Thm_N4Code_even_sub_two_iff

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {n3 n5 n6 : ℕ} (hn3 : 2 ≤ n3)
    (h : SameParity n3 n5 (n6 + 1)) :
    SameParity (n3 - 2) (n6 + 1) n5 := by
  rcases h with ⟨h35, h56p⟩
  constructor
  · exact (even_sub_two_iff hn3).trans (h35.trans h56p)
  · exact h56p.symm
end N4Code
