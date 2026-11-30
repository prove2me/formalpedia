-- Prove2me | solution 1 for N4Code.perm3_cases
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:45:49.162523+00:00
-- url     : https://prove2.me/submissions/e3b81095-3d78-4c28-867c-380b8623b3b4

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
theorem _root_.solution {s3 s5 s6 : ℕ} (h3 : s3 = 3 ∨ s3 = 5 ∨ s3 = 6)
    (h5 : s5 = 3 ∨ s5 = 5 ∨ s5 = 6) (h6 : s6 = 3 ∨ s6 = 5 ∨ s6 = 6)
    (h35 : s3 ≠ s5) (h36 : s3 ≠ s6) (h56 : s5 ≠ s6) :
    (s3 = 3 ∧ s5 = 5 ∧ s6 = 6) ∨ (s3 = 3 ∧ s5 = 6 ∧ s6 = 5) ∨
    (s3 = 5 ∧ s5 = 3 ∧ s6 = 6) ∨ (s3 = 5 ∧ s5 = 6 ∧ s6 = 3) ∨
    (s3 = 6 ∧ s5 = 3 ∧ s6 = 5) ∨ (s3 = 6 ∧ s5 = 5 ∧ s6 = 3) := by
  have h3lo : 3 ≤ s3 := by rcases h3 with h3 | h3 | h3 <;> omega
  have h3hi : s3 ≤ 6 := by rcases h3 with h3 | h3 | h3 <;> omega
  have h5lo : 3 ≤ s5 := by rcases h5 with h5 | h5 | h5 <;> omega
  have h5hi : s5 ≤ 6 := by rcases h5 with h5 | h5 | h5 <;> omega
  have h6lo : 3 ≤ s6 := by rcases h6 with h6 | h6 | h6 <;> omega
  have h6hi : s6 ≤ 6 := by rcases h6 with h6 | h6 | h6 <;> omega
  interval_cases s3 <;> interval_cases s5 <;> interval_cases s6 <;> omega
end N4Code
