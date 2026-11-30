-- Prove2me | solution 1 for GroundTheory.Automorphic.GodementJacquet.exists_fixed_prod
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T16:35:31.025474+00:00
-- url     : https://prove2.me/submissions/fe14cc28-20ee-48b4-af13-6eb86918fefc

import Mathlib
import Definitions.hex_46.hex_b0.Def_GroundTheory_AutomorphicForms_GL2_GJFEDefs
import Definitions.hex_70.hex_91.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlockPoint
import Definitions.hex_44.hex_1c.Def_GroundTheory_AutomorphicForms_GL2_GJFEBlock
import Theorems.hex_a1.hex_3c.Thm_GroundTheory_Automorphic_GLnLocal_congruenceSubgroup_antitone
import Theorems.hex_dc.hex_bc.Thm_GroundTheory_Automorphic_GLnLocal_hasBasis_nhds_one
import Theorems.hex_ea.hex_82.Thm_GroundTheory_Automorphic_exists_openSubgroup_isCompact_subset
import Theorems.hex_28.hex_6b.Thm_GroundTheory_Automorphic_mem_fixedVectors


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementJacquet
open GLnLocal MeasureTheory Polynomial GJMatrix
open scoped NNReal
variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  {m : ℕ} [NeZero m] [MeasurableSpace (GL (Fin m) F)] [BorelSpace (GL (Fin m) F)]
  {H : Type*} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]
  [T2Space H] [TotallyDisconnectedSpace H]
  {W : Type*} [AddCommGroup W] [Module ℂ W] {σ : Representation ℂ (GL (Fin m) F × H) W}
namespace GroundTheory.Automorphic.GodementJacquet
theorem _root_.solution (hσ : IsSmooth σ) (v : W) (r₀ : ℕ) (K₀' : Subgroup H)
    (hK₀'c : IsCompact (K₀' : Set H)) (hK₀'o : IsOpen (K₀' : Set H)) :
    ∃ r ≥ r₀, ∃ K' : Subgroup H, K' ≤ K₀' ∧ IsCompact (K' : Set H) ∧ IsOpen (K' : Set H) ∧
      v ∈ fixedVectors σ ((congruenceSubgroup F m r).prod K') := by
  have hst : (stabilizerOf σ v : Set (GL (Fin m) F × H)) ∈ nhds (1, 1) :=
    (hσ v).mem_nhds (one_mem _)
  obtain ⟨u, hu, t, ht, hut⟩ := mem_nhds_prod_iff.1 hst
  obtain ⟨r₁, -, hr₁⟩ := (hasBasis_nhds_one F m).mem_iff.1 hu
  obtain ⟨K'', hK''c, hK''t⟩ := exists_openSubgroup_isCompact_subset ht
  refine ⟨max r₀ r₁, le_max_left _ _, K''.toSubgroup ⊓ K₀', inf_le_right, ?_, ?_, ?_⟩
  · exact hK₀'c.of_isClosed_subset (K''.isClosed.inter (Subgroup.isClosed_of_isOpen _ hK₀'o))
      Set.inter_subset_right
  · exact K''.isOpen.inter hK₀'o
  · refine mem_fixedVectors.2 fun k hk => ?_
    obtain ⟨hk1, hk2⟩ := Subgroup.mem_prod.1 hk
    have hk1' : k.1 ∈ u := hr₁ (congruenceSubgroup_antitone F m (le_max_right r₀ r₁) hk1)
    have hk2' : k.2 ∈ t := hK''t (Subgroup.mem_inf.1 hk2).1
    exact mem_stabilizerOf.1 (hut ⟨hk1', hk2'⟩)
end GroundTheory.Automorphic.GodementJacquet
