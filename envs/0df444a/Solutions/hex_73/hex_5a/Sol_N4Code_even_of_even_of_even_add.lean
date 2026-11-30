-- Prove2me | solution 1 for N4Code.even_of_even_of_even_add
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:11.80134+00:00
-- url     : https://prove2.me/submissions/a8df3fce-5d83-4d95-88db-77c10271d50d

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {a b : ℕ} (hab : Even (a + b)) (ha : Even a) : Even b := by
  rcases hab with ⟨k, hk⟩
  rcases ha with ⟨m, hm⟩
  refine ⟨k - m, by omega⟩
end N4Code
