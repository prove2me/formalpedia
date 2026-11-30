-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_openSubgroup_le_fixing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:54:45.05755+00:00
-- url     : https://prove2.me/submissions/a812f125-07c2-4e53-99b2-93ab2249c37b

import Mathlib
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_68.hex_eb.Def_GroundTheory_ProfiniteCohomology_EulerChar
import Definitions.hex_66.hex_79.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveSnake
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_a7.hex_8a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_Devissage
import Theorems.hex_5a.hex_05.Thm_GroundTheory_ProfCoh_isOpen_stabilizer
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer



set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory
universe u
attribute [local instance 2000] Rep.hV2
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
omit [IsTopologicalGroup G]
namespace GroundTheory.ProfCoh
theorem _root_.solution (U W₀ : OpenSubgroup G) (M : Rep.{u} k (U : Subgroup G))
    [IsDiscreteRep M] [Finite M] :
    ∃ (V : OpenSubgroup G) (_ : (V : Subgroup G) ≤ U), V ≤ W₀ ∧
      ∀ (g : (V : Subgroup G).subgroupOf U) (m : M), M.ρ g m = m := by
  let F : Subgroup (U : Subgroup G) := ⨅ m : M, stabilizer M.ρ m
  have hF : IsOpen (F : Set (U : Subgroup G)) := by
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun m => isOpen_stabilizer M m
  have hFG : IsOpen ((F.map (U : Subgroup G).subtype : Subgroup G) : Set G) := by
    rw [Subgroup.coe_map]
    exact U.isOpen.isOpenMap_subtype_val _ hF
  let V : OpenSubgroup G :=
    { toSubgroup := F.map (U : Subgroup G).subtype ⊓ W₀
      isOpen' := hFG.inter W₀.isOpen }
  refine ⟨V, fun x hx => ?_, fun x hx => hx.2, fun g m => ?_⟩
  · obtain ⟨y, -, rfl⟩ := Subgroup.mem_map.1 hx.1
    exact y.2
  · have hg : ((g : (U : Subgroup G)) : G) ∈ F.map (U : Subgroup G).subtype :=
      (Subgroup.mem_subgroupOf.1 g.2).1
    obtain ⟨y, hy, hyg⟩ := Subgroup.mem_map.1 hg
    have hyg' : y = (g : (U : Subgroup G)) := Subtype.ext hyg
    rw [← hyg']
    exact (mem_stabilizer _ _ _).1 (Subgroup.mem_iInf.1 hy m)
end GroundTheory.ProfCoh
