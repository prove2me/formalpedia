-- Prove2me | solution 1 for N4Code.even_add_ge_odd_add_two
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:37:51.676598+00:00
-- url     : https://prove2.me/submissions/ebfeae18-929b-4d83-9bd0-8dfe3a242429

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
namespace N4Code
theorem _root_.solution {a b q : ℕ} (hparA : Even a) (hparB : Even b)
    (hge : a + b ≥ 2 * q + 1) :
    a + b ≥ 2 * q + 2 := by
  by_cases h : a + b = 2 * q + 1
  · have hodd : Odd (a + b) := by rw [h]; exact ⟨q, by omega⟩
    have heven : Even (a + b) := by
      rcases hparA with ⟨r, hr⟩
      rcases hparB with ⟨s, hs⟩
      refine ⟨r + s, ?_⟩
      rw [hr, hs]
      omega
    exact False.elim ((Nat.not_even_iff_odd.mpr hodd) heven)
  · omega
end N4Code
