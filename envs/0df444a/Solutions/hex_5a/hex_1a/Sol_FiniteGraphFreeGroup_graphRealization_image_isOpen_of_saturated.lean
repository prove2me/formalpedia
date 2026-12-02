-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphRealization_image_isOpen_of_saturated
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:02:31.886148+00:00
-- url     : https://prove2.me/submissions/d75f6c2b-aa89-4875-ab96-15a811bac7c9

import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.InducedMaps
import Mathlib.Topology.Connected.PathConnected
import Mathlib.Topology.Constructions
import Mathlib.Topology.Order
import Definitions.hex_df.hex_c0.Def_FiniteGraphFreeGroup_Proof
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
import Theorems.hex_a7.hex_29.Thm_FiniteGraphFreeGroup_graphRealization_isOpen_iff
import Theorems.hex_25.hex_63.Thm_FiniteGraphFreeGroup_graphRealization_image_preimage_eq_of_saturated

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution
    {V : Type u} [Quiver.{u} V] {s : Set (graphRealizationPre V)}
    (hs : ∀ {x y : graphRealizationPre V},
      Relation.EqvGen (graphRealizationGenerator (V := V)) x y →
        (x ∈ s ↔ y ∈ s))
    (hopen : IsOpen s) :
    IsOpen (graphRealizationQuotient '' s) := by
  rw [graphRealization_isOpen_iff,
    graphRealization_image_preimage_eq_of_saturated hs]
  exact hopen
end FiniteGraphFreeGroup
