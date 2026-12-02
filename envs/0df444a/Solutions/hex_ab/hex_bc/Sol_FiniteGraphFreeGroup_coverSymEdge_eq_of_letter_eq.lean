-- Prove2me | solution 1 for FiniteGraphFreeGroup.coverSymEdge_eq_of_letter_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:11:14.20882+00:00
-- url     : https://prove2.me/submissions/4a3bd966-7ed0-4747-ab0d-215ee076c67a

import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.GroupTheory.FreeGroup.Reduce
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
import Definitions.hex_19.hex_b8.Def_FiniteGraphFreeGroup_TopologicalCover
import Definitions.hex_82.hex_0a.Def_FiniteGraphFreeGroup_TreeContraction
import Definitions.hex_6e.hex_4d.Def_FiniteGraphFreeGroup_Consequences
import Definitions.hex_34.hex_eb.Def_FiniteGraphFreeGroup_TopologicalComparison
import Theorems.hex_f6.hex_31.Thm_FiniteGraphFreeGroup_graphCoverCostarEquiv_map_eq_of_total_eq
import Theorems.hex_72.hex_25.Thm_FiniteGraphFreeGroup_graphCoverPreMap_edge
import Theorems.hex_65.hex_cc.Thm_FiniteGraphFreeGroup_graphCoverPreMap_vertex
import Theorems.hex_f3.hex_c9.Thm_FiniteGraphFreeGroup_graphCoverRootVertex_projection
import Theorems.hex_71.hex_b9.Thm_FiniteGraphFreeGroup_graphCoverStarEquiv_map_eq_of_total_eq
import Theorems.hex_19.hex_3e.Thm_FiniteGraphFreeGroup_graphFundamentalGroupBasis_repr_apply
import Theorems.hex_e2.hex_5a.Thm_FiniteGraphFreeGroup_graphFundamentalGroupRootEquiv_refl
import Theorems.hex_93.hex_0c.Thm_FiniteGraphFreeGroup_graphHalf_coe
import Theorems.hex_e7.hex_fb.Thm_FiniteGraphFreeGroup_graphHalf_lt_one
import Theorems.hex_d1.hex_e4.Thm_FiniteGraphFreeGroup_graphHalf_not_lt_zero
import Theorems.hex_7e.hex_b6.Thm_FiniteGraphFreeGroup_graphHalf_pos
import Theorems.hex_de.hex_73.Thm_FiniteGraphFreeGroup_graphRealizationMap_edgePath
import Theorems.hex_ae.hex_2b.Thm_FiniteGraphFreeGroup_graphRealizationMap_quotient
import Theorems.hex_db.hex_1e.Thm_FiniteGraphFreeGroup_graphRealizationMap_vertex
import Theorems.hex_99.hex_50.Thm_FiniteGraphFreeGroup_one_not_lt_graphHalf
attribute [local simp] FiniteGraphFreeGroup.graphCoverPreMap_edge
attribute [local simp] FiniteGraphFreeGroup.graphCoverPreMap_vertex
attribute [local simp] FiniteGraphFreeGroup.graphCoverRootVertex_projection
attribute [local simp] FiniteGraphFreeGroup.graphFundamentalGroupBasis_repr_apply
attribute [local simp] FiniteGraphFreeGroup.graphFundamentalGroupRootEquiv_refl
attribute [local simp] FiniteGraphFreeGroup.graphHalf_coe
attribute [local simp] FiniteGraphFreeGroup.graphHalf_lt_one
attribute [local simp] FiniteGraphFreeGroup.graphHalf_not_lt_zero
attribute [local simp] FiniteGraphFreeGroup.graphHalf_pos
attribute [local simp] FiniteGraphFreeGroup.graphRealizationMap_edgePath
attribute [local simp] FiniteGraphFreeGroup.graphRealizationMap_quotient
attribute [local simp] FiniteGraphFreeGroup.graphRealizationMap_vertex
attribute [local simp] FiniteGraphFreeGroup.one_not_lt_graphHalf



set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
open ContinuousMap
noncomputable section
universe u
open FiniteGraphFreeGroup
variable {V : Type u} [Quiver.{u} V]
namespace FiniteGraphFreeGroup
theorem _root_.solution {root : V}
    {a b c : Symmetrify (graphCoverVertex root)}
    (e : @Quiver.Hom (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) a b)
    (f : @Quiver.Hom (Symmetrify (graphCoverVertex root))
      (Quiver.symmetrifyQuiver (graphCoverVertex root)) a c)
    (h : coverSymEdgeLetter e = coverSymEdgeLetter f) : HEq e f := by
  change graphCoverVertex root at a b c
  cases e with
  | inl e =>
      cases f with
      | inl f =>
          have htot :
              (⟨a.1, b.1, e.1⟩ : Quiver.Total V) =
                ⟨a.1, c.1, f.1⟩ := by
            simpa [coverSymEdgeLetter] using congrArg Prod.fst h
          have hstar := graphCoverStarEquiv_map_eq_of_total_eq
            a ⟨a, b, e⟩ ⟨a, c, f⟩ rfl rfl htot
          have hstar' := (graphCoverStarEquiv root a).injective hstar
          cases hstar'
          exact HEq.rfl
      | inr f =>
          simp [coverSymEdgeLetter] at h
  | inr e =>
      cases f with
      | inl f =>
          simp [coverSymEdgeLetter] at h
      | inr f =>
          have htot :
              (⟨b.1, a.1, e.1⟩ : Quiver.Total V) =
                ⟨c.1, a.1, f.1⟩ := by
            simpa [coverSymEdgeLetter] using congrArg Prod.fst h
          have hcostar := graphCoverCostarEquiv_map_eq_of_total_eq
            a ⟨b, a, e⟩ ⟨c, a, f⟩ rfl rfl htot
          have hcostar' := (graphCoverCostarEquiv root a).injective hcostar
          cases hcostar'
          exact HEq.rfl
end FiniteGraphFreeGroup
