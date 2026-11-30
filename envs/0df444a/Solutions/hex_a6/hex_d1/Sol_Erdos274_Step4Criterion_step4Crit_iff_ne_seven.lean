-- Prove2me | solution 1 for Erdos274.Step4Criterion.step4Crit_iff_ne_seven
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:35:02.588751+00:00
-- url     : https://prove2.me/submissions/2544d637-e85a-4132-9fc9-f4b74f304d91

module
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_a0.hex_50.Def_Erdos274_KnownCases_Solvable_Step4Criterion
public import Theorems.hex_ec.hex_73.Thm_Erdos274_Step4Criterion_step4Crit_of_prime
public import Theorems.hex_ef.hex_f4.Thm_Erdos274_Step4Criterion_not_step4Crit_seven

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Criterion
open Finset PrimeOrder
namespace Erdos274.Step4Criterion
theorem _root_.solution {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    step4Crit p ↔ p ≠ 7 :=
  ⟨fun h h7 ↦ not_step4Crit_seven (h7 ▸ h), step4Crit_of_prime hp h5⟩
end Erdos274.Step4Criterion
