-- Prove2me | solution 1 for GroundTheory.ProfCoh.kummerTorsHom_cohomologyConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T23:48:06.82824+00:00
-- url     : https://prove2.me/submissions/dfa5fdde-92a3-4471-8a73-bc0199ab38d5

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
  (N : Subgroup G) {T O : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep T] [IsDiscreteRep O]
  {n : ℕ} {f : T ⟶ O} {w : f ≫ (n • 𝟙 O) = 0} (hS : (ShortComplex.mk f (n • 𝟙 O) w).ShortExact)
variable [N.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution (i : ℕ) (g : G) (x : cohomology (Rep.res N.subtype T) i) :
    ((kummerTorsHom N hS i ((cohomologyConj T N i g).hom x) : TorsN _ n) :
        cohomology (Rep.res N.subtype O) i) =
      (cohomologyConj O N i g).hom (kummerTorsHom N hS i x) :=
  (congrArg (fun φ => φ.hom x) (cohomologyConj_naturality T N f i g)).symm
end GroundTheory.ProfCoh
