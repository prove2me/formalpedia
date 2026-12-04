-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_openNormalSubgroup_constOnCosets
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T15:04:05.773449+00:00
-- url     : https://prove2.me/submissions/0214f07c-ded0-458b-a509-53941dede1e0

import Mathlib
import Definitions.hex_2a.hex_09.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_CdpOpenSubgroupLe
import Definitions.hex_99.hex_9b.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_NotDvdSuperIndexBotOfIsProPGroup
import Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
import Definitions.hex_f9.hex_c9.Def_GroundTheory_ProfiniteCohomology_Factor
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_d8.hex_ef.Def_GroundTheory_ProfiniteCohomology_OfNatRelIndexSupAntitone
import Definitions.hex_36.hex_5c.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_Closed
import Theorems.hex_ca.hex_fc.Thm_GroundTheory_ProfCoh_exists_openNormalSubgroup_fin_of_isLocallyConstant
import Theorems.hex_75.hex_c1.Thm_GroundTheory_ProfCoh_exists_subgroupOf_le
import Theorems.hex_f1.hex_10.Thm_GroundTheory_ProfCoh_isDiscreteRep_iff_forall_exists_openNormalSubgroup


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
open CategoryTheory Topology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [TotallyDisconnectedSpace G] (M : Rep.{u} k G) [IsDiscreteRep M]
namespace GroundTheory.ProfCoh
theorem _root_.solution {H : Subgroup G} (hH : IsClosed (H : Set G))
    {n : ℕ} {c : (Fin n → H) → M} (hc : IsLocallyConstant c) :
    ∃ V : OpenNormalSubgroup G, ConstOnCosets (V : Subgroup G) c ∧
      ∀ v ∈ (V : Subgroup G), ∀ x, M.ρ v (c x) = c x := by
  have : CompactSpace H := isCompact_iff_compactSpace.mp hH.isCompact
  obtain ⟨W, hW⟩ := exists_openNormalSubgroup_fin_of_isLocallyConstant hc
  obtain ⟨V₂, hV₂⟩ := exists_subgroupOf_le W
  have hdisc := (isDiscreteRep_iff_forall_exists_openNormalSubgroup M).1 inferInstance
  choose Um hUm using hdisc
  have : Finite (Set.range c) := hc.range_finite.to_subtype
  obtain ⟨V, hV⟩ := OpenNormalSubgroup.exists_le_of_finite
    (fun o : Option (Set.range c) => o.elim V₂ fun m => Um m.1)
  refine ⟨V, fun x y hxy => hW x y fun i => hV₂ ?_, fun v hv x => ?_⟩
  · rw [Subgroup.mem_subgroupOf, Subgroup.coe_mul, Subgroup.coe_inv]
    exact hV none (hxy i)
  · exact (Representation.mem_invariants _ _).1 (hUm (c x)) ⟨v, hV (some ⟨c x, x, rfl⟩) hv⟩
end GroundTheory.ProfCoh
