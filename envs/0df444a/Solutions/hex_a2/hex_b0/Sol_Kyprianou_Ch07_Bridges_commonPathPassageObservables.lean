-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.commonPathPassageObservables
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T19:05:57.547778+00:00
-- url     : https://prove2.me/submissions/fd90bcb2-0886-4f59-bd5e-99aa7dfc3735

import Definitions.hex_f5.hex_06.Def_Kyprianou_Ch07_QuintuplePrePassageObservables
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) (X Y : NNReal → Omega → Real)
    (hEq : ∀ᵐ w ∂P, ∀ t, Y t w = X t w) :
    ∀ᵐ w ∂P, ∀ x : Real,
      let death : Omega → WithTop NNReal := fun _ => ⊤
      (Kyprianou.Ch05.PassageFinite Y death x w ↔
        Kyprianou.Ch05.PassageFinite X death x w) ∧
      Kyprianou.Ch05.passageFiniteTime Y death x w =
        Kyprianou.Ch05.passageFiniteTime X death x w ∧
      Kyprianou.Ch05.passageOvershoot Y death x w =
        Kyprianou.Ch05.passageOvershoot X death x w ∧
      Kyprianou.Ch07.maximumBeforeUpcrossing Y x w =
        Kyprianou.Ch07.maximumBeforeUpcrossing X x w ∧
      Kyprianou.Ch07.lastMaximumContactBeforeUpcrossing Y x w =
        Kyprianou.Ch07.lastMaximumContactBeforeUpcrossing X x w ∧
      (∀ t : NNReal, Kyprianou.Ch06.runningMaximum Y t w =
        Kyprianou.Ch06.runningMaximum X t w) := by
  filter_upwards [hEq] with w hw
  intro x
  have ht : Kyprianou.Ch05.strictUpcrossing Y (fun _ => ⊤) x w =
      Kyprianou.Ch05.strictUpcrossing X (fun _ => ⊤) x w := by
    simp only [Kyprianou.Ch05.strictUpcrossing, hw]
  have hf : Kyprianou.Ch05.passageFiniteTime Y (fun _ => ⊤) x w =
      Kyprianou.Ch05.passageFiniteTime X (fun _ => ⊤) x w := by
    simp only [Kyprianou.Ch05.passageFiniteTime, ht]
  have hm (t : NNReal) : Kyprianou.Ch06.runningMaximum Y t w =
      Kyprianou.Ch06.runningMaximum X t w := by
    simp only [Kyprianou.Ch06.runningMaximum, hw]
  refine ⟨?_, hf, ?_, ?_, ?_, hm⟩
  · simp only [Kyprianou.Ch05.PassageFinite, ht]
  · simp only [Kyprianou.Ch05.passageOvershoot, hf, hw]
  · simp only [Kyprianou.Ch07.maximumBeforeUpcrossing, hf, hw]
  · simp only [Kyprianou.Ch07.lastMaximumContactBeforeUpcrossing, hf, hw, hm]
