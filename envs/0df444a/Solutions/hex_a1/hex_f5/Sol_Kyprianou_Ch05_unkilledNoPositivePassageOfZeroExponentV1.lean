-- Prove2me | solution 1 for Kyprianou.Ch05.unkilledNoPositivePassageOfZeroExponentV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T20:27:52.504604+00:00
-- url     : https://prove2.me/submissions/919ba118-9a69-4dd1-8fc7-513793c3b8d3

import Theorems.hex_e6.hex_a7.Thm_Kyprianou_Ch05_subordinator_zero_of_unitLaplace
import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_63.hex_3c.Def_Kyprianou_Ch05_WeakPassageObservables
open MeasureTheory Filter Set ProbabilityTheory
open scoped ENNReal NNReal Topology
set_option autoImplicit false
open Kyprianou.Ch05
/-- An unkilled subordinator with zero exponent at one never crosses a positive level. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → Real) (death : Omega → WithTop NNReal)
    (Phi : Real → Real) (hKilled : IsKilledSubordinator P Y death 0)
    (hLaplaceLaw : ∀ (t : NNReal) (theta : Real), 0 ≤ theta →
      (∫ w, Real.exp (-theta * Y t w) ∂P) = Real.exp (-(t : Real) * Phi theta))
    (hzero : Phi 1 = 0) :
    ∀ᵐ w ∂P, ∀ x : Real, 0 < x → ¬ PassageFinite Y death x w := by
  have h := Kyprianou.Ch05.subordinator_zero_of_unitLaplace P Y hKilled.1.1
    hKilled.1.2 1 zero_lt_one (fun n => by
      rw [hLaplaceLaw (n : NNReal) 1 zero_le_one,hzero,mul_zero,Real.exp_zero])
  filter_upwards [h] with w hw
  intro x hx
  simp [PassageFinite,strictUpcrossing,hw,not_lt_of_ge hx.le]
  intro a ha
  obtain ⟨t,ht,_⟩ := ha
  exact False.elim ht
