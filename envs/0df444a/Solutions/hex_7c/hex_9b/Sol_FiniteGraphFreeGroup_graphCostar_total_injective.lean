-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphCostar_total_injective
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:08:53.986869+00:00
-- url     : https://prove2.me/submissions/62497d93-45e7-4871-af73-aac549e53934

import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
import Definitions.hex_19.hex_b8.Def_FiniteGraphFreeGroup_TopologicalCover

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution {V : Type u} [Quiver.{u} V]
    {x : V} : Function.Injective (fun s : Quiver.Costar x =>
      (⟨s.1, x, s.2⟩ : Quiver.Total V)) := by
  rintro ⟨y, e⟩ ⟨z, f⟩ h
  cases h
  rfl
end FiniteGraphFreeGroup
