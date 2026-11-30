-- Prove2me | solution 1 for N4Code.r2_case14_par
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:20:39.672713+00:00
-- url     : https://prove2.me/submissions/0ef8dbea-8150-4737-8420-84727678939d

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
theorem _root_.solution {a b c : ℕ} (hpar1 : ¬ SameParity a b c) (hpar2 : ¬ SameParity (a + 1) b c)
    (hpar3 : ¬ SameParity a (b + 1) c) : SameParity a b (c + 1) := by
  by_cases hEa : Even a <;> by_cases hEb : Even b <;> by_cases hEc : Even c
  · exfalso; exact hpar1 (by simp [SameParity, hEa, hEb, hEc])
  · simp [SameParity, hEa, hEb, hEc, Nat.even_add_one]
  · exfalso; exact hpar3 (by simp [SameParity, hEa, hEb, hEc, Nat.even_add_one])
  · exfalso; exact hpar2 (by simp [SameParity, hEa, hEb, hEc, Nat.even_add_one])
  · exfalso; exact hpar2 (by simp [SameParity, hEa, hEb, hEc, Nat.even_add_one])
  · exfalso; exact hpar3 (by simp [SameParity, hEa, hEb, hEc, Nat.even_add_one])
  · simp [SameParity, hEa, hEb, hEc, Nat.even_add_one]
  · exfalso; exact hpar1 (by simp [SameParity, hEa, hEb, hEc])
end N4Code
