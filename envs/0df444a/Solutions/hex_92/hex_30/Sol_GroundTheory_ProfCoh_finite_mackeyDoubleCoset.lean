-- Prove2me | solution 1 for GroundTheory.ProfCoh.finite_mackeyDoubleCoset
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:36:44.039495+00:00
-- url     : https://prove2.me/submissions/c254f56e-6f1b-429f-a1d0-5dd4d947289a

import Mathlib
import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
import Definitions.hex_b0.hex_a0.Def_GroundTheory_ProfiniteCohomology_MackeyDefs
import Theorems.hex_a2.hex_ba.Thm_GroundTheory_ProfCoh_mackeyProj_hom_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer


attribute [local simp] GroundTheory.ProfCoh.mackeyProj_hom_apply

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
variable (U : Subgroup G) (ι : H →* G)
variable (N : Rep.{u} k U)
namespace GroundTheory.ProfCoh
theorem _root_.solution [U.FiniteIndex] : Finite (MackeyDoubleCoset U ι) := by
  have : Finite (G ⧸ U) := Subgroup.finite_quotient_of_finiteIndex
  refine Finite.of_surjective (fun c : G ⧸ U => Quotient.liftOn' c
    (fun y => DoubleCoset.mk U ι.range y⁻¹) fun a b hab => ?_) ?_
  · rw [QuotientGroup.leftRel_apply] at hab
    rw [DoubleCoset.eq]
    exact ⟨(a⁻¹ * b)⁻¹, U.inv_mem hab, 1, ι.range.one_mem, by group⟩
  · intro d
    induction d using Quotient.inductionOn' with
    | h y => exact ⟨(y⁻¹ : G), by simp⟩
end GroundTheory.ProfCoh
