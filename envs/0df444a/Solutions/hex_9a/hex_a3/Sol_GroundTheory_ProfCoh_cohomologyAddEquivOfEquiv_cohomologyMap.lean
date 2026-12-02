-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyAddEquivOfEquiv_cohomologyMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:27:58.64402+00:00
-- url     : https://prove2.me/submissions/468f267b-e1ef-4cd9-b58c-bcd8c142dffe

import Mathlib
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
import Definitions.hex_84.hex_22.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_Scalars
import Theorems.hex_d7.hex_47.Thm_GroundTheory_ProfCoh_cohomologyAddEquivOfEquiv_mapAlong
import Theorems.hex_26.hex_c7.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id_eq_cohomologyMap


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
theorem _root_.solution {B : Rep.{u} k G} {B' : Rep.{u} k' G}
    [IsDiscreteRep B] [IsDiscreteRep B'] (eB : B ≃+ B')
    (heB : ∀ (g : G) (b : B), eB (B.ρ g b) = B'.ρ g (eB b))
    (f : A ⟶ B) (f' : A' ⟶ B') (hf : ∀ a : A, eB (f.hom a) = f'.hom (e a)) (n : ℕ)
    (x : cohomology A n) :
    cohomologyAddEquivOfEquiv eB heB n ((cohomologyMap f n).hom x) =
      (cohomologyMap f' n).hom (cohomologyAddEquivOfEquiv e he n x) := by
  have key := cohomologyAddEquivOfEquiv_mapAlong e he (MonoidHom.id G) continuous_id eB heB f f'
    hf n x
  rwa [cohomologyMapAlong_id_eq_cohomologyMap, cohomologyMapAlong_id_eq_cohomologyMap] at key
end GroundTheory.ProfCoh
