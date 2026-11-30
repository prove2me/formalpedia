-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyInfl_tgClass
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T21:53:28.96434+00:00
-- url     : https://prove2.me/submissions/00511179-792f-45a0-b740-3c7b76438e22

import Mathlib
import Definitions.hex_81.hex_df.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Transgression
import Definitions.hex_4f.hex_85.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_FiveTerm
import Theorems.hex_d2.hex_0f.Thm_GroundTheory_ProfCoh_coe_cohomologyResInv_apply
import Theorems.hex_55.hex_22.Thm_GroundTheory_GroupCoh_coe_restrictionInv_apply
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_26.hex_11.Thm_GroundTheory_ProfCoh_cochainsMapAlong_tgCochain
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_dd.hex_0d.Thm_GroundTheory_ProfCoh_iCycles_cocycleOf
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_d7.hex_81.Thm_P2M_GroundTheory_ProfCoh_homology__succ_eq_zero_iff_e4b9472ff267
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.coe_restrictionInv_apply
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply


attribute [local simp] GroundTheory.ProfCoh.coe_cohomologyResInv_apply

set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
variable {A N}
namespace GroundTheory.ProfCoh
theorem _root_.solution (z : cocycles (Rep.res N.subtype A) 1) {y : G → A}
    (hy : IsTgLift A N (cocycleOneApply A N z) y) (hyc : IsLocallyConstant y) :
    (cohomologyInfl A N 2).hom (tgClass z hy hyc) = 0 := by
  simp only [tgClass]
  rw [cohomologyInfl, cohomologyMapAlong]
  erw [homologyMap_homologyπ_apply]
  refine (homologyπ_succ_eq_zero_iff _ 1 _).2 ⟨liftCochain A hyc, ?_⟩
  rw [iCycles_cyclesMap_apply, iCycles_cocycleOf]
  exact (cochainsMapAlong_tgCochain _ hy hyc).symm
end GroundTheory.ProfCoh
