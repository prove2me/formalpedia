-- Prove2me | solution 1 for GroundTheory.ProfCoh.cochainsMapAlong_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T07:49:29.475131+00:00
-- url     : https://prove2.me/submissions/c07d6687-6598-4a68-9ef4-9e70fed453b6

import Mathlib
import Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom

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
    (f : Rep.res φ A ⟶ B) (g : Rep.res ψ A ⟶ B) (h : φ = ψ) (hfg : ∀ a : A, f.hom a = g.hom a) :
    cochainsMapAlong φ hφ f = cochainsMapAlong ψ hψ g := by
  subst h
  have : f = g := by
    ext a
    exact hfg a
  subst this
  rfl
end GroundTheory.ProfCoh
