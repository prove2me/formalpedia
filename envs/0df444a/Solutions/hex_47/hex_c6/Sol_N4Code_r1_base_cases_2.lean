-- Prove2me | solution 2 for N4Code.r1_base_cases
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:43:59.121113+00:00
-- url     : https://prove2.me/submissions/778978c6-f0c4-49c8-83dc-071522a1484f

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
theorem _root_.solution {A B C k : ℕ} (hk : 1 ≤ k) (hord : C ≤ B ∧ B ≤ A)
    (hsum : A + B + C = k + 1 + k + k) (hsp : A - C ≤ 3) :
    (A = k + 1 ∧ B = k ∧ C = k) ∨ (A = k + 1 ∧ B = k + 1 ∧ C = k - 1) ∨
      (A = k + 2 ∧ B = k ∧ C = k - 1) := by
  have hA : A = C ∨ A = C + 1 ∨ A = C + 2 ∨ A = C + 3 := by omega
  rcases hA with hA0 | hA1 | hA2 | hA3
  · -- A = C
    exfalso
    omega
  · -- A = C + 1
    have hcand : B = C ∨ B = C + 1 := by omega
    rcases hcand with hB0 | hB1
    · left
      omega
    · exfalso
      omega
  · -- A = C + 2
    have hcand : B = C ∨ B = C + 1 ∨ B = C + 2 := by omega
    rcases hcand with hB0 | hB1 | hB2
    · exfalso
      omega
    · exfalso
      omega
    · right; left
      omega
  · -- A = C + 3
    have hcand : B = C ∨ B = C + 1 ∨ B = C + 2 ∨ B = C + 3 := by omega
    rcases hcand with hB0 | hB1 | hB2 | hB3
    · exfalso
      omega
    · right; right
      omega
    · exfalso
      omega
    · exfalso
      omega
end N4Code
