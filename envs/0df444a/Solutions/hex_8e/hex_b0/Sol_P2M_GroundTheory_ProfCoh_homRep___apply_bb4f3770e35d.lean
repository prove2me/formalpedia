-- Prove2me | solution 1 for P2M_GroundTheory_ProfCoh_homRep___apply_bb4f3770e35d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-02T11:18:22.240558+00:00
-- url     : https://prove2.me/submissions/1d8903ba-6d92-461c-b0e3-dc932b77a876

import Mathlib
import Definitions.hex_11.hex_f9.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CohomologyMapTensorRightMorCompCohomologyConj
import Definitions.hex_ee.hex_f8.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CoprimeTwist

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
open CategoryTheory MonoidalCategory Representation
universe u
variable {k G : Type u} [Field k] [Group G]
namespace GroundTheory.ProfCoh
theorem _root_.solution (T M : Rep.{u} k G) (g : G) (f : T →ₗ[k] M) :
    (homRep T M).ρ g f = M.ρ g ∘ₗ f ∘ₗ T.ρ g⁻¹ :=
  rfl
end GroundTheory.ProfCoh
