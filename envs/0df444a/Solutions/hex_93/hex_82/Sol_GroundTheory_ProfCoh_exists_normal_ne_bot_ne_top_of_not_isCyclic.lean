-- Prove2me | solution 1 for GroundTheory.ProfCoh.exists_normal_ne_bot_ne_top_of_not_isCyclic
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T22:48:57.627571+00:00
-- url     : https://prove2.me/submissions/c8d81885-065b-4187-9450-ca7c56640206

import Mathlib
import Definitions.hex_f8.hex_b2.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderCyclic
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_9a.hex_d9.Def_GroundTheory_LocalFields_RamificationStructure
import Definitions.hex_95.hex_b6.Def_GroundTheory_LocalFields_IntermediateField
import Definitions.hex_c5.hex_29.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_OrderBound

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
open CategoryTheory CategoryTheory.Limits IntermediateField
universe u
namespace GroundTheory.ProfCoh
theorem _root_.solution {G : Type*} [Group G] [Group.IsSolvable G]
    (h : ¬IsCyclic G) : ∃ N : Subgroup G, N.Normal ∧ N ≠ ⊥ ∧ N ≠ ⊤ := by
  by_contra hN
  push Not at hN
  have : Nontrivial G := by
    by_contra ht
    rw [not_nontrivial_iff_subsingleton] at ht
    exact h inferInstance
  have : IsSimpleGroup G :=
    { eq_bot_or_eq_top_of_normal := fun N hN' => by
        by_cases hb : N = ⊥
        · exact Or.inl hb
        · exact Or.inr (hN N hN' hb) }
  have hcomm := (IsSimpleGroup.comm_iff_isSolvable (G := G)).2 inferInstance
  let _ : CommGroup G := { (inferInstance : Group G) with mul_comm := hcomm }
  exact h IsSimpleGroup.isCyclic
end GroundTheory.ProfCoh
