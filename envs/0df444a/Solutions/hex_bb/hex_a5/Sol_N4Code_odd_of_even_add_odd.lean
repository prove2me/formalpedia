-- Prove2me | solution 1 for N4Code.odd_of_even_add_odd
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:28:23.128666+00:00
-- url     : https://prove2.me/submissions/432c8956-880b-4fe0-aed3-560085b50f06

import Definitions.hex_17.hex_8a.Def_N4Code_TwoColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_93.hex_c8.Def_N4Code_Reduction

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
open scoped BigOperators
namespace N4Code
theorem _root_.solution {a b : ℕ} (hab : Even (a + b)) (ha : Odd a) : Odd b := by
  rcases hab with ⟨k, hk⟩
  rcases ha with ⟨m, hm⟩
  refine ⟨k - m - 1, by omega⟩
end N4Code
