-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyMap_tensorHom_cup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T21:35:33.166671+00:00
-- url     : https://prove2.me/submissions/b879a9ad-3294-4f39-8252-82a5d4564b09

import Mathlib
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Theorems.hex_c6.hex_9e.Thm_GroundTheory_GroupCoh_tensorHom_cupCochain
import Theorems.hex_0b.hex_b0.Thm_GroundTheory_ProfCoh_cocycles_ext
import Theorems.hex_ec.hex_48.Thm_GroundTheory_ProfCoh_cohomology_induction_on
import Theorems.hex_ef.hex_99.Thm_P2M_GroundTheory_ProfCoh_cochainOf_cocycle__cyclesMap_707e785ea34b
import Theorems.hex_c5.hex_ed.Thm_P2M_GroundTheory_ProfCoh_cohomologyMap_cohomology__80579e690d8c
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory TensorProduct groupCohomology GroundTheory.GroupCoh
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
variable {A A' B B' : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep A'] [IsDiscreteRep B]
  [IsDiscreteRep B'] {p q n : ℕ}
omit [TopologicalSpace H] [IsTopologicalGroup H]
namespace GroundTheory.ProfCoh
theorem _root_.solution (f : A ⟶ A') (g : B ⟶ B') (h : p + q = n)
    (x : cohomology A p) (y : cohomology B q) :
    cohomologyMap (f ⊗ₘ g) n (cup h x y) = cup h (cohomologyMap f p x) (cohomologyMap g q y) := by
  induction x using cohomology_induction_on with | h x => ?_
  induction y using cohomology_induction_on with | h y => ?_
  rw [cup_cohomologyπ, cohomologyMap_cohomologyπ, cohomologyMap_cohomologyπ,
    cohomologyMap_cohomologyπ, cup_cohomologyπ]
  congr 1
  apply cocycles_ext
  rw [cochainOf_cocycleι_cyclesMap, cocycleι_cupCocycles, cocycleι_cupCocycles,
    cochainOf_cupLocallyConstant, cochainOf_cupLocallyConstant, cochainOf_cocycleι_cyclesMap,
    cochainOf_cocycleι_cyclesMap]
  funext s
  exact tensorHom_cupCochain f g h _ _ s
end GroundTheory.ProfCoh
