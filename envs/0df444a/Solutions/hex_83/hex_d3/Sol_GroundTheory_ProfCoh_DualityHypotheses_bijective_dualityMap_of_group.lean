-- Prove2me | solution 1 for GroundTheory.ProfCoh.DualityHypotheses.bijective_dualityMap_of_group
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T09:06:52.183481+00:00
-- url     : https://prove2.me/submissions/4fb2e989-3916-45d6-9cd8-bda79f40c425

import Mathlib
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
import Definitions.hex_7c.hex_56.Def_GroundTheory_ProfiniteCohomology_PoincareDuality
import Theorems.hex_dc.hex_6c.Thm_GroundTheory_ProfCoh_DualityHypotheses_bijective_dualityMap
import Theorems.hex_fa.hex_95.Thm_GroundTheory_ProfCoh_bijective_cohomologyRes_top
import Theorems.hex_4b.hex_e9.Thm_GroundTheory_ProfCoh_resTensorIso_inv_comp_resFunctor_map_evalPairing
import Theorems.hex_77.hex_f5.Thm_GroundTheory_ProfCoh_GroupDualityHypotheses_bijective_dualityMap
import Theorems.hex_87.hex_75.Thm_GroundTheory_ProfCoh_bijective_of_bijective_comp
import Theorems.hex_53.hex_15.Thm_GroundTheory_ProfCoh_cohomologyRes_cupPairing
import Theorems.hex_52.hex_a0.Thm_GroundTheory_ProfCoh_dualityMap_apply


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
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {n : ℕ} {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
open GroundTheory.ProfCoh.DualityHypotheses
variable (H : DualityHypotheses n D)
variable [NeZero n]
include H
namespace GroundTheory.ProfCoh.DualityHypotheses
theorem _root_.solution (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M]
    (hM : ∀ m : M, n • m = 0) {r s : ℕ} (h : r + s = 2) :
    Function.Bijective (dualityMap D h H.tTop M) := by
  have : Finite (Rep.res ((⊤ : OpenSubgroup G) : Subgroup G).subtype M) := inferInstanceAs (Finite M)
  have hU := H.bijective_dualityMap ⊤ (Rep.res ((⊤ : OpenSubgroup G) : Subgroup G).subtype M)
    hM h
  refine bijective_of_bijective_comp hU (bijective_cohomologyRes_top M r)
    (γ := (cohomologyRes (dualRep D M) ((⊤ : OpenSubgroup G) : Subgroup G) s).hom.toAddMonoidHom)
    (bijective_cohomologyRes_top (dualRep D M) s) fun x y => ?_
  rw [dualityMap_apply, dualityMap_apply]
  change (H.t ⊤) (cohomologyRes D ((⊤ : OpenSubgroup G) : Subgroup G) 2
    (cupPairing (evalPairing D M) h x y)) = _
  rw [cohomologyRes_cupPairing, resTensorIso_inv_comp_resFunctor_map_evalPairing]
  rfl
end GroundTheory.ProfCoh.DualityHypotheses
