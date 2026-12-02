-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyAddEquivOfEquiv_cohomologyConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:27:57.711156+00:00
-- url     : https://prove2.me/submissions/372286c5-3ba6-4290-aca4-4d7925dbdc0e

import Mathlib
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
import Definitions.hex_84.hex_22.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_Scalars
import Theorems.hex_d7.hex_47.Thm_GroundTheory_ProfCoh_cohomologyAddEquivOfEquiv_mapAlong

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory groupCohomology
universe u
variable {k k' G : Type u} [CommRing k] [CommRing k'] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {A : Rep.{u} k G} {A' : Rep.{u} k' G} [IsDiscreteRep A]
  [IsDiscreteRep A'] (e : A ≃+ A') (he : ∀ (g : G) (a : A), e (A.ρ g a) = A'.ρ g (e a))
namespace GroundTheory.ProfCoh
theorem _root_.solution (N : Subgroup G) [N.Normal] (n : ℕ) (g : G)
    (x : cohomology (Rep.res N.subtype A) n) :
    cohomologyAddEquivOfEquiv (A := Rep.res N.subtype A) (A' := Rep.res N.subtype A') e
        (fun s a => he s a) n ((cohomologyConj A N n g).hom x) =
      (cohomologyConj A' N n g).hom
        (cohomologyAddEquivOfEquiv (A := Rep.res N.subtype A) (A' := Rep.res N.subtype A') e
          (fun s a => he s a) n x) :=
  cohomologyAddEquivOfEquiv_mapAlong (A := Rep.res N.subtype A) (A' := Rep.res N.subtype A') e
    (fun s a => he s a) (GroundTheory.GroupCoh.conjHom N g) (continuous_conjHom N g)
    (B := Rep.res N.subtype A) (B' := Rep.res N.subtype A') e (fun s a => he s a)
    (GroundTheory.GroupCoh.conjMor A N g) (GroundTheory.GroupCoh.conjMor A' N g) (fun a => he g a) n x
end GroundTheory.ProfCoh
