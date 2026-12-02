-- Prove2me | solution 1 for GroundTheory.ProfCoh.cupPairing_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T09:39:29.119964+00:00
-- url     : https://prove2.me/submissions/7b9f9590-196a-4be5-b5c4-ef274a1b9e64

import Mathlib
import Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
import Definitions.hex_28.hex_70.Def_GroundTheory_ProfiniteCohomology_CupProducts_Pairing

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory TensorProduct groupCohomology GroundTheory.GroupCoh
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G]
variable {A B C : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep C] {p q n : ℕ}
namespace GroundTheory.ProfCoh
theorem _root_.solution (μ : A ⊗ B ⟶ C) (h : p + q = n) (x : cohomology A p)
    (y : cohomology B q) : cupPairing μ h x y = cohomologyMap μ n (cup h x y) :=
  rfl
end GroundTheory.ProfCoh
