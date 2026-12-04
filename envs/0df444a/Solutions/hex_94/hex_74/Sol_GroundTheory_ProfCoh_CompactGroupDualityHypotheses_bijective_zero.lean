-- Prove2me | solution 1 for GroundTheory.ProfCoh.CompactGroupDualityHypotheses.bijective_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:20:35.331479+00:00
-- url     : https://prove2.me/submissions/ee303ad9-5734-40e5-800b-381d988d0414

import Mathlib
import Definitions.hex_fd.hex_fb.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Natural
import Definitions.hex_25.hex_9e.Def_GroundTheory_ProfiniteCohomology_PoincarePairs_Devissage
import Theorems.hex_fc.hex_79.Thm_GroundTheory_ProfCoh_CompactGroupDualityHypotheses_injective_zero
import Theorems.hex_66.hex_9e.Thm_GroundTheory_ProfCoh_CompactGroupDualityHypotheses_surjective_zero
import Theorems.hex_03.hex_6a.Thm_GroundTheory_ProfCoh_GroupDualityHypotheses_injective_zero
import Theorems.hex_7c.hex_52.Thm_GroundTheory_ProfCoh_GroupDualityHypotheses_surjective_zero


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
  [∀ v, IsTopologicalGroup (Hv v)] {φ : ∀ v, Hv v →ₜ* G}
  {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
  {t : compactCohomologyRes φ D 3 →+ ZMod n} {U₀ : OpenSubgroup G}
open GroundTheory.ProfCoh.CompactGroupDualityHypotheses
variable (H : CompactGroupDualityHypotheses φ n D t U₀)
include H
namespace GroundTheory.ProfCoh.CompactGroupDualityHypotheses
theorem _root_.solution (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M]
    (hM : ∀ m : M, n • m = 0) :
    Function.Bijective (compactDualityMap φ D (rfl : 0 + 3 = 3) t M) :=
  ⟨H.injective_zero M hM, H.surjective_zero M hM⟩
end GroundTheory.ProfCoh.CompactGroupDualityHypotheses
