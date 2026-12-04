-- Prove2me | solution 1 for GroundTheory.ProfCoh.CompactGroupDualityHypotheses.finite_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T21:40:26.21703+00:00
-- url     : https://prove2.me/submissions/ae216c1c-c4d9-43ae-a3dc-8a957e5f849a

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
import Theorems.hex_53.hex_78.Thm_GroundTheory_ProfCoh_finite_of_nonempty_addEquiv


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
open CategoryTheory MonoidalCategory Limits
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
open GroundTheory.ProfCoh.CompactGroupDualityHypotheses
variable {φ} {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
  {t : compactCohomologyRes φ D 3 →+ ZMod n} {U₀ : OpenSubgroup G}
  (H : CompactGroupDualityHypotheses φ n D t U₀)
include H
namespace GroundTheory.ProfCoh.CompactGroupDualityHypotheses
theorem _root_.solution : Finite D :=
  finite_of_nonempty_addEquiv H.nonempty_addEquiv
end GroundTheory.ProfCoh.CompactGroupDualityHypotheses
