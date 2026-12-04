-- Prove2me | solution 1 for GroundTheory.ProfCoh.cdp_le_iff_of_isProPGroup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:54:30.470962+00:00
-- url     : https://prove2.me/submissions/58b57bab-1331-4e5b-bbfb-086b8d98fdd7

import Mathlib
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_d8.hex_ef.Def_GroundTheory_ProfiniteCohomology_OfNatRelIndexSupAntitone
import Definitions.hex_b0.hex_50.Def_GroundTheory_ProfiniteCohomology_IsProPGroupSubgroupIffIsPGroupMap
import Definitions.hex_99.hex_9b.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_NotDvdSuperIndexBotOfIsProPGroup
import Theorems.hex_e1.hex_c0.Thm_GroundTheory_ProfCoh_exists_bijective_hom_of_isProPGroup
import Theorems.hex_9d.hex_ca.Thm_GroundTheory_GroupCoh_indSES_obj_g
import Theorems.hex_9e.hex_0b.Thm_GroundTheory_ProfCoh_Supernatural_exp_ofNat
import Theorems.hex_21.hex_5c.Thm_GroundTheory_ProfCoh_Supernatural_ofNat_one
import Theorems.hex_4e.hex_fc.Thm_GroundTheory_ProfCoh_cdp_le_iff_forall_simple
import Theorems.hex_61.hex_67.Thm_GroundTheory_ProfCoh_cohomologyCoindCokernelIso_hom
import Theorems.hex_e7.hex_95.Thm_GroundTheory_ProfCoh_cohomologyMap_comp
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_1b.hex_37.Thm_GroundTheory_ProfCoh_subsingleton_cohomology_of_cdp_le
import Theorems.hex_3f.hex_e1.Thm_P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
import Theorems.hex_f0.hex_95.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
import Theorems.hex_d3.hex_1d.Thm_P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.indSES_obj_g
attribute [local simp] GroundTheory.ProfCoh.Supernatural.exp_ofNat
attribute [local simp] GroundTheory.ProfCoh.Supernatural.ofNat_one
attribute [local simp] GroundTheory.ProfCoh.cohomologyCoindCokernelIso_hom
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_map____b9067ca7808e
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__c57492aa2d98
attribute [local simp] P2M_GroundTheory_GroupCoh_indSES_obj_X__e6c60d2b2881



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
namespace GroundTheory.ProfCoh
theorem _root_.solution {p : ℕ} (hp : p.Prime) (hG : IsProPGroup p G) (n : ℕ) :
    cdp p G ≤ n ↔
      Subsingleton (cohomology (Rep.trivial (ULift.{u} ℤ) G (ULift.{u} (ZMod p))) (n + 1)) := by
  have hpf : Fact p.Prime := ⟨hp⟩
  constructor
  · intro h
    refine subsingleton_cohomology_of_cdp_le hp h _ (fun a => ?_) (Nat.lt_succ_self n)
    ext
    simp
  · intro h
    rw [cdp_le_iff_forall_simple hp]
    intro A _ hsimple hA
    obtain ⟨f, hf⟩ := exists_bijective_hom_of_isProPGroup hp hG A hsimple hA
    have : Mono f := (Rep.mono_iff_injective _).2 hf.1
    have : Epi f := (Rep.epi_iff_surjective _).2 hf.2
    have : IsIso f := isIso_of_mono_of_epi f
    refine ⟨fun x y => ?_⟩
    have key : ∀ z : cohomology A (n + 1),
        (cohomologyMap f (n + 1)).hom ((cohomologyMap (inv f) (n + 1)).hom z) = z := by
      intro z
      change (cohomologyMap (inv f) (n + 1) ≫ cohomologyMap f (n + 1)).hom z = z
      rw [← cohomologyMap_comp, IsIso.inv_hom_id, cohomologyMap_id]
      rfl
    rw [← key x, ← key y, Subsingleton.elim ((cohomologyMap (inv f) (n + 1)).hom x)]
end GroundTheory.ProfCoh
