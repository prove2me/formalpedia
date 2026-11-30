-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyMapAlong_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T07:58:05.297318+00:00
-- url     : https://prove2.me/submissions/212aaeea-b80e-446c-a4bb-d44597484ca0

import Mathlib
import Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Theorems.hex_be.hex_24.Thm_GroundTheory_ProfCoh_cochainsMapAlong_congr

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
open CategoryTheory
universe u
variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
variable {A : Rep.{u} k G} {B : Rep.{u} k H} [IsDiscreteRep A] [IsDiscreteRep B]
namespace GroundTheory.ProfCoh
theorem _root_.solution {φ ψ : H →* G} (hφ : Continuous φ) (hψ : Continuous ψ)
    (f : Rep.res φ A ⟶ B) (g : Rep.res ψ A ⟶ B) (h : φ = ψ) (hfg : ∀ a : A, f.hom a = g.hom a)
    (n : ℕ) : cohomologyMapAlong φ hφ f n = cohomologyMapAlong ψ hψ g n := by
  rw [cohomologyMapAlong, cohomologyMapAlong, cochainsMapAlong_congr hφ hψ f g h hfg]
end GroundTheory.ProfCoh
