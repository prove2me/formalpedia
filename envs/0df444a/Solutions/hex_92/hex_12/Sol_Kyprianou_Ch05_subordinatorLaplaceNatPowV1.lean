-- Prove2me | solution 1 for Kyprianou.Ch05.subordinatorLaplaceNatPowV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T07:36:02.933667+00:00
-- url     : https://prove2.me/submissions/deebe0f8-d5e8-48b6-a28d-53ce494da659

import Theorems.hex_1e.hex_94.Thm_Kyprianou_Ch05_subordinatorLaplaceMultiplicative
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05
/-- Integer-time Laplace transforms are geometric -/
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (hKilled : IsKilledSubordinator P Y death 0) :
    ∀ n : Nat, (∫⁻ w, ENNReal.ofReal (Real.exp (-Y (n : NNReal) w)) ∂P) =
      (∫⁻ w, ENNReal.ofReal (Real.exp (-Y 1 w)) ∂P) ^ n := by
  let g : NNReal → ENNReal := fun t => ∫⁻ w, ENNReal.ofReal (Real.exp (-Y t w)) ∂P
  intro n
  change g (n : NNReal) = g 1 ^ n
  induction n with
  | zero =>
    simp [g, hKilled.1.1.start_zero]
  | succ n ih =>
    rw [Nat.cast_succ, show g ((n : NNReal) + 1) = g (n : NNReal) * g 1 by
      simpa only [g, neg_one_mul] using
        subordinatorLaplaceMultiplicative P Y hKilled.1 1 (by norm_num) (n : NNReal) 1,
      ih, pow_succ]
