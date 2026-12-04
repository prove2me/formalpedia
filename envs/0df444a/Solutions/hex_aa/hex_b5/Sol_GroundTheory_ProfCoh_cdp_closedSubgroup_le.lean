-- Prove2me | solution 1 for GroundTheory.ProfCoh.cdp_closedSubgroup_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:23:33.788102+00:00
-- url     : https://prove2.me/submissions/118174f2-ad9a-47c9-b0a0-0aeb2fe78f15

import Mathlib
import Definitions.hex_36.hex_5c.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_Closed
import Definitions.hex_ac.hex_37.Def_GroundTheory_ProfiniteCohomology_NotDvdSuperIndexIffMap
import Definitions.hex_33.hex_02.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_Subgroup
import Theorems.hex_9f.hex_4e.Thm_GroundTheory_ProfCoh_finite_of_isSimpleOrder
import Theorems.hex_ae.hex_9d.Thm_GroundTheory_ProfCoh_isDiscreteRep_coindFixedRep
import Theorems.hex_56.hex_74.Thm_GroundTheory_ProfCoh_summandMap_comp_coindFixedEval
import Theorems.hex_4e.hex_fc.Thm_GroundTheory_ProfCoh_cdp_le_iff_forall_simple
import Theorems.hex_f8.hex_31.Thm_GroundTheory_ProfCoh_cdp_openSubgroup_le
import Theorems.hex_e7.hex_95.Thm_GroundTheory_ProfCoh_cohomologyMap_comp
import Theorems.hex_a5.hex_36.Thm_GroundTheory_ProfCoh_exists_cohomologyResLE_eq
import Theorems.hex_75.hex_c1.Thm_GroundTheory_ProfCoh_exists_subgroupOf_le
import Theorems.hex_f1.hex_10.Thm_GroundTheory_ProfCoh_isDiscreteRep_iff_forall_exists_openNormalSubgroup
import Theorems.hex_1b.hex_37.Thm_GroundTheory_ProfCoh_subsingleton_cohomology_of_cdp_le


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
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G]
attribute [local instance 2000] Rep.hV2
namespace GroundTheory.ProfCoh
theorem _root_.solution {p : ℕ} (hp : p.Prime) {H : Subgroup G} (hH : IsClosed (H : Set G)) :
    cdp p H ≤ cdp p G := by
  by_cases htop : cdp p G = ⊤
  · rw [htop]
    exact le_top
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 htop
  have hcd : cdp p G ≤ n := hn ▸ le_rfl
  rw [← hn]
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  rw [cdp_le_iff_forall_simple hp]
  intro A _ hsimple hA
  have hfin : Finite A := finite_of_isSimpleOrder hp A hsimple hA

  have hdisc := (isDiscreteRep_iff_forall_exists_openNormalSubgroup A).1 inferInstance
  choose W hW using hdisc
  obtain ⟨W₀, hW₀⟩ := OpenNormalSubgroup.exists_le_of_finite W
  obtain ⟨V, hV⟩ := exists_subgroupOf_le W₀
  have hfix : ∀ h : H, (h : G) ∈ (V : Subgroup G) → ∀ a : A, A.ρ h a = a := by
    intro h hh a
    have hh' : h ∈ (W a : Subgroup H) := hW₀ a (hV (Subgroup.mem_subgroupOf.2 hh))
    exact (Representation.mem_invariants _ _).1 (hW a) ⟨h, hh'⟩

  have hM : IsDiscreteRep (coindFixedRep H (V : Subgroup G) A) :=
    isDiscreteRep_coindFixedRep H (V : Subgroup G) A V.isOpen'
  have hMH : IsDiscreteRep (Rep.res H.subtype (coindFixedRep H (V : Subgroup G) A)) :=
    isDiscreteRep_res_subtype _ H
  have hMp : ∀ m : coindFixedRep H (V : Subgroup G) A, p • m = 0 := fun m =>
    Subtype.ext (Subtype.ext (funext fun x => hA (m.1.1 x)))

  have hvan : Subsingleton (cohomology (Rep.res H.subtype (coindFixedRep H (V : Subgroup G) A))
      (n + 1)) := by
    refine ⟨fun y₁ y₂ => ?_⟩
    suffices h0 : ∀ y : cohomology (Rep.res H.subtype (coindFixedRep H (V : Subgroup G) A)) (n + 1),
        y = 0 by rw [h0 y₁, h0 y₂]
    intro y
    obtain ⟨U, hUo, hHU, y', rfl⟩ := exists_cohomologyResLE_eq _ hH (n + 1) y
    have hU : cdp p U ≤ n := (cdp_openSubgroup_le p ⟨U, hUo⟩).trans hcd
    have : IsDiscreteRep (Rep.res U.subtype (coindFixedRep H (V : Subgroup G) A)) :=
      isDiscreteRep_res_subtype _ U
    have hs := subsingleton_cohomology_of_cdp_le hp hU
      (Rep.res U.subtype (coindFixedRep H (V : Subgroup G) A)) (fun m => hMp m) (Nat.lt_succ_self n)
    rw [Subsingleton.elim y' 0, map_zero]

  refine ⟨fun x₁ x₂ => ?_⟩
  have key : ∀ x : cohomology A (n + 1), x =
      (cohomologyMap (coindFixedEval H (V : Subgroup G) A) (n + 1)).hom
        ((cohomologyMap (summandMap hfix) (n + 1)).hom x) := by
    intro x
    change x = (cohomologyMap (summandMap hfix) (n + 1) ≫
      cohomologyMap (coindFixedEval H (V : Subgroup G) A) (n + 1)).hom x
    rw [← cohomologyMap_comp, summandMap_comp_coindFixedEval, cohomologyMap_id]
    rfl
  rw [key x₁, key x₂, Subsingleton.elim ((cohomologyMap (summandMap hfix) (n + 1)).hom x₁)]
end GroundTheory.ProfCoh
