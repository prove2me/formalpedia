-- Prove2me | solution 1 for GroundTheory.ProfCoh.conjActionOf_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T23:40:29.493625+00:00
-- url     : https://prove2.me/submissions/ca9814f2-ab94-4181-bab0-21dfd1e3651f

import Mathlib
import Definitions.hex_7a.hex_b7.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_H0IsoHomCohomologyClassZero
import Definitions.hex_66.hex_79.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveSnake
import Definitions.hex_14.hex_95.Def_GroundTheory_ProfiniteCohomology_GlobalEulerCharacteristic_KummerSeq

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
noncomputable section
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (N : Subgroup G) [N.Normal] [CompactSpace N] {Γ : Type*} [Group Γ] (π : G →* Γ)
  (hπ : Function.Surjective π) (hker : π.ker ≤ N)
namespace GroundTheory.ProfCoh
theorem _root_.solution (A : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep A] (i : ℕ) (g : G)
    (x : cohomology (Rep.res N.subtype A) i) :
    (letI := conjActionOf N π hπ hker A i; π g • x) = (cohomologyConj A N i g).hom x :=
  congrArg (fun φ => φ.hom x)
    (cohomologyConj_eq_of_map_eq N π hker A i (Function.surjInv_eq hπ (π g)))
end GroundTheory.ProfCoh
