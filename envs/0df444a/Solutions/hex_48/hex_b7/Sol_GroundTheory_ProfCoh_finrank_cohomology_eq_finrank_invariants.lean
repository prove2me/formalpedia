-- Prove2me | solution 1 for GroundTheory.ProfCoh.finrank_cohomology_eq_finrank_invariants
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-02T11:18:28.204158+00:00
-- url     : https://prove2.me/submissions/2813f148-737d-42d5-b294-d62505875326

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
variable {k G : Type u} [Field k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] (P : OpenSubgroup G) [(P : Subgroup G).Normal] (T M : Rep.{u} k G)
  [IsDiscreteRep T] [IsDiscreteRep M]
  (hT : ∀ (g : (P : Subgroup G)) (t : T), T.ρ g t = t)
  (hM : ∀ (g : (P : Subgroup G)) (m : M), M.ρ g m = m)
variable [Module.Finite k M] (hTr : Module.finrank k T = 1)
  (hP : ((P : Subgroup G).index : k) ≠ 0)
include hTr hP
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) :
    Module.finrank k (cohomology M n) = Module.finrank k
      ((cohomologyConjRep T (P : Subgroup G) n).tprod
        (quotientRep (P : Subgroup G) (homRep T M) (homRep_ρ_of_mem P T M hT hM))).invariants :=
  (coprimeTwistEquiv P T M hT hM hTr hP n).finrank_eq
end GroundTheory.ProfCoh
