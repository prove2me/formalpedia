-- Prove2me | solution 1 for Scott1972.ContinuousLattice.proposition_2_9
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T05:43:32.405684+00:00
-- url     : https://prove2.me/submissions/75823f1b-2683-45db-9490-4e97d9b6c98a

import Definitions.hex_b6.hex_87.Def_Scott1972_ContinuousLattice_MilnerCorrection
import Definitions.hex_9f.hex_e3.Def_Scott1972_ContinuousLattice_ScottMaps
import Definitions.hex_38.hex_67.Def_Scott1972_ContinuousLattice_Injective
import Mathlib.Order.Preorder.Finite
import Definitions.hex_06.hex_9b.Def_Scott1972_ContinuousLattice_Constructions
import Theorems.hex_d2.hex_66.Thm_Scott1972_ContinuousLattice_proposition_2_9_a
import Theorems.hex_42.hex_0c.Thm_Scott1972_ContinuousLattice_proposition_2_9_b

set_option autoImplicit true
open Scott1972 Scott1972.ContinuousLattice
open Topology Set
variable {D : Type*} [CompleteLattice D]
namespace Scott1972.ContinuousLattice
theorem _root_.solution {ι : Type*} (E : ι → Type*) [∀ i, CompleteLattice (E i)]
    (hE : ∀ i, IsContinuousLattice (E i)) :
    IsContinuousLattice (∀ i, E i) ∧
      (scottTopologicalSpace : TopologicalSpace (∀ i, E i)) =
        @Pi.topologicalSpace ι E (fun _ => scottTopologicalSpace) :=
  ⟨proposition_2_9_a E hE, proposition_2_9_b E hE⟩
end Scott1972.ContinuousLattice
