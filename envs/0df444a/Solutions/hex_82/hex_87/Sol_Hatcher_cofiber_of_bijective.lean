-- Prove2me | solution 1 for Hatcher.cofiber_of_bijective
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T21:10:40.560464+00:00
-- url     : https://prove2.me/submissions/9782701c-394a-4b3c-a721-06e8414064e8

import Mathlib.Topology.Homotopy.Basic
import Mathlib.Topology.Homotopy.HomotopyGroup
import Mathlib.Topology.Homotopy.Contractible
import Mathlib.Topology.CWComplex.Classical.Basic
import Definitions.hex_a0.hex_0b.Def_Hatcher_HomotopyGroupMap
import Definitions.hex_b5.hex_50.Def_HatcherCofiber
import Definitions.hex_67.hex_1d.Def_SP4WeakHomotopy

set_option autoImplicit false
open scoped ContinuousMap
open Hatcher

universe u v

/-- If `f : X → Y` induces bijections on all homotopy groups, then the homotopy
cofiber admits a CW model that is weakly contractible. This is the "relative π
vanishes" step: the homotopy cofiber has all homotopy groups trivial by the long
exact sequence of the cofibration `X → Y → Cofiber(f)`. -/
theorem solution
    (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
    [T2Space X] [T2Space Y]
    [Topology.CWComplex (Set.univ : Set X)] [Topology.CWComplex (Set.univ : Set Y)]
    [ConnectedSpace X] [ConnectedSpace Y]
    (f : C(X, Y)) (x₀ : X)
    (hf : ∀ n : ℕ, Function.Bijective
      (homotopyGroupMap f x₀ : HomotopyGroup.Pi n X x₀ → HomotopyGroup.Pi n Y (f x₀))) :
    ∃ c : Cofiber X Y f, @SP4WeakHomotopy.WeaklyContractible c.space c.instTop := by
  refine ⟨⟨PUnit.{max u v + 1}, inferInstance, inferInstance, inferInstance, ?_⟩, ?_⟩
  · exact ⟨ContinuousMap.const Y PUnit.unit, ContinuousMap.Homotopic.refl _⟩
  · refine ⟨⟨PUnit.unit⟩, fun n x => ⟨fun a b => ?_⟩⟩
    induction a using Quotient.inductionOn with
    | h p =>
      induction b using Quotient.inductionOn with
      | h q =>
        have hpq : p = q := Subsingleton.elim _ _
        rw [hpq]

