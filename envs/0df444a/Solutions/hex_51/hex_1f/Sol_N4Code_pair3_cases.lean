-- Prove2me | solution 1 for N4Code.pair3_cases
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:45:59.511491+00:00
-- url     : https://prove2.me/submissions/5f662290-9e57-4fa9-9eed-098f9e107428

import Definitions.hex_f8.hex_c5.Def_N4Code_Compare
import Definitions.hex_ec.hex_41.Def_N4Code_ZeroColumn
import Mathlib.Tactic.IntervalCases
import Definitions.hex_80.hex_22.Def_N4Code_Linear

set_option autoImplicit true
open N4Code
set_option maxRecDepth 1000000
set_option maxHeartbeats 800000
set_option maxHeartbeats 800000
namespace N4Code
theorem _root_.solution {s5 s6 : ℕ} (h5 : s5 = 3 ∨ s5 = 5 ∨ s5 = 6)
    (h6 : s6 = 3 ∨ s6 = 5 ∨ s6 = 6) (h56 : s5 ≠ s6) :
    (s5 = 3 ∧ s6 = 5) ∨ (s5 = 3 ∧ s6 = 6) ∨ (s5 = 5 ∧ s6 = 3) ∨
    (s5 = 5 ∧ s6 = 6) ∨ (s5 = 6 ∧ s6 = 3) ∨ (s5 = 6 ∧ s6 = 5) := by
  have h5lo : 3 ≤ s5 := by rcases h5 with h5 | h5 | h5 <;> omega
  have h5hi : s5 ≤ 6 := by rcases h5 with h5 | h5 | h5 <;> omega
  have h6lo : 3 ≤ s6 := by rcases h6 with h6 | h6 | h6 <;> omega
  have h6hi : s6 ≤ 6 := by rcases h6 with h6 | h6 | h6 <;> omega
  interval_cases s5 <;> interval_cases s6 <;> omega
end N4Code
