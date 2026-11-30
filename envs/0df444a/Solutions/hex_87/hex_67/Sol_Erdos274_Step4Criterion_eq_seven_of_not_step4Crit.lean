-- Prove2me | solution 1 for Erdos274.Step4Criterion.eq_seven_of_not_step4Crit
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:35:41.85661+00:00
-- url     : https://prove2.me/submissions/01d9da99-c48c-436e-8167-deaaa23586d9

module
public import Definitions.hex_b1.hex_05.Def_Erdos274_Arithmetic_PrimeOrder
public import Mathlib.Tactic.NormNum.Prime
public import Definitions.hex_a0.hex_50.Def_Erdos274_KnownCases_Solvable_Step4Criterion
public import Theorems.hex_a6.hex_d1.Thm_Erdos274_Step4Criterion_step4Crit_iff_ne_seven

set_option autoImplicit true
@[expose] public section
public section
open Erdos274
open Erdos274.Step4Criterion
open Finset PrimeOrder
namespace Erdos274.Step4Criterion
theorem _root_.solution {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p)
    (hc : ¬ step4Crit p) : p = 7 :=
  not_not.mp (mt (step4Crit_iff_ne_seven hp h5).mpr hc)
end Erdos274.Step4Criterion
