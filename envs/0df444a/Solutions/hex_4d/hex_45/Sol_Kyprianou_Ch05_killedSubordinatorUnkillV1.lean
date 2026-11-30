-- Prove2me | solution 1 for Kyprianou.Ch05.killedSubordinatorUnkillV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T23:50:38.537983+00:00
-- url     : https://prove2.me/submissions/64856f38-38fc-43f0-9d3c-ef81c9db5cc0

import Mathlib.Probability.Independence.Basic
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Set Filter ProbabilityTheory
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch05

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (Y : NNReal → Omega → ℝ) (death : Omega → WithTop NNReal)
    (eta : ℝ) (hKilled : IsKilledSubordinator P Y death eta) :
    IsKilledSubordinator P Y (fun _ => (⊤ : WithTop NNReal)) 0  := by
  refine ⟨hKilled.1,le_rfl,measurable_const,fun _ _ => rfl,?_,?_⟩
  · intro t
    have he : {w : Omega | (t : WithTop NNReal) < ⊤} = univ := by
      ext w
      exact iff_of_true (WithTop.coe_lt_top t) (mem_univ w)
    rw [he,measure_univ]
    simp
  · change IndepFun (fun _ : Omega => (⊤ : WithTop NNReal))
      (fun w t => Y t w) P
    exact indepFun_const_left _ _
