-- Prove2me | solution 1 for GroundTheory.ProfCoh.resTrivMor_hom_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T10:37:59.7306+00:00
-- url     : https://prove2.me/submissions/2e292170-8aea-4a91-82d0-454fba5f332a

import Mathlib
import Definitions.hex_bd.hex_ce.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_Descent
import Definitions.hex_b9.hex_68.Def_GroundTheory_ProfiniteCohomology_InflationRestriction
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_47.hex_fe.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_VanishingCore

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
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) [N.Normal]
omit [TopologicalSpace G] [IsTopologicalGroup G] [N.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution {X Y : Rep.{u} k G} (hX : ∀ (m : N) (x : X), X.ρ m x = x)
    (hY : ∀ (m : N) (y : Y), Y.ρ m y = y) (f : X →ₗ[k] Y) (x : X) :
    (resTrivMor N hX hY f).hom x = f x :=
  rfl
end GroundTheory.ProfCoh
