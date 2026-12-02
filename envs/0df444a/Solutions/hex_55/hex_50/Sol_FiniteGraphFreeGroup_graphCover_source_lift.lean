-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphCover_source_lift
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:06:27.20928+00:00
-- url     : https://prove2.me/submissions/3ea3ef15-3ec1-4fa3-a5a7-4d744ecdb22f

import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Homotopy.Lifting
import Definitions.hex_52.hex_e2.Def_FiniteGraphFreeGroup_Cover
import Definitions.hex_2e.hex_e2.Def_FiniteGraphFreeGroup_Realization
import Definitions.hex_19.hex_b8.Def_FiniteGraphFreeGroup_TopologicalCover
import Theorems.hex_93.hex_0c.Thm_FiniteGraphFreeGroup_graphHalf_coe
import Theorems.hex_7e.hex_b6.Thm_FiniteGraphFreeGroup_graphHalf_pos
import Theorems.hex_e7.hex_fb.Thm_FiniteGraphFreeGroup_graphHalf_lt_one
import Theorems.hex_d1.hex_e4.Thm_FiniteGraphFreeGroup_graphHalf_not_lt_zero
import Theorems.hex_99.hex_50.Thm_FiniteGraphFreeGroup_one_not_lt_graphHalf
import Theorems.hex_ae.hex_2b.Thm_FiniteGraphFreeGroup_graphRealizationMap_quotient
import Theorems.hex_f3.hex_c9.Thm_FiniteGraphFreeGroup_graphCoverRootVertex_projection
import Theorems.hex_65.hex_cc.Thm_FiniteGraphFreeGroup_graphCoverPreMap_vertex
import Theorems.hex_72.hex_25.Thm_FiniteGraphFreeGroup_graphCoverPreMap_edge
import Theorems.hex_de.hex_73.Thm_FiniteGraphFreeGroup_graphRealizationMap_edgePath
import Theorems.hex_db.hex_1e.Thm_FiniteGraphFreeGroup_graphRealizationMap_vertex
attribute [local simp] FiniteGraphFreeGroup.graphRealizationMap_edgePath
attribute [local simp] FiniteGraphFreeGroup.graphRealizationMap_vertex


attribute [local simp] FiniteGraphFreeGroup.graphHalf_coe
attribute [local simp] FiniteGraphFreeGroup.graphHalf_pos
attribute [local simp] FiniteGraphFreeGroup.graphHalf_lt_one
attribute [local simp] FiniteGraphFreeGroup.graphHalf_not_lt_zero
attribute [local simp] FiniteGraphFreeGroup.one_not_lt_graphHalf
attribute [local simp] FiniteGraphFreeGroup.graphRealizationMap_quotient
attribute [local simp] FiniteGraphFreeGroup.graphCoverRootVertex_projection
attribute [local simp] FiniteGraphFreeGroup.graphCoverPreMap_vertex
attribute [local simp] FiniteGraphFreeGroup.graphCoverPreMap_edge

set_option autoImplicit true
open Set Function
open CategoryTheory CategoryTheory.SingleObj Quiver
open unitInterval
noncomputable section
universe u
open FiniteGraphFreeGroup
namespace FiniteGraphFreeGroup
theorem _root_.solution
    {V : Type u} [Quiver.{u} V] {root : V}
    (x : graphCoverVertex root) (e : Quiver.Total V)
    (h : x.1 = e.left) :
    ∃ d : Quiver.Total (graphCoverVertex root),
      d.left = x ∧
        (⟨d.left.1, d.right.1, d.hom.1⟩ : Quiver.Total V) = e := by
  let s : Quiver.Star x.1 := ⟨e.right, h.symm ▸ e.hom⟩
  let l : Quiver.Star x := (graphCoverStarEquiv root x).symm s
  let d : Quiver.Total (graphCoverVertex root) := ⟨x, l.1, l.2⟩
  refine ⟨d, rfl, ?_⟩
  have hl := (graphCoverStarEquiv root x).apply_symm_apply s
  change (⟨l.1.1, l.2.1⟩ : Quiver.Star x.1) = s at hl
  have hl' := (Sigma.ext_iff.mp hl).2
  have hright : l.1.1 = e.right := congrArg Sigma.fst hl
  have hhom : l.2.1 ≍ h.symm ▸ e.hom := hl'
  change (⟨x.1, l.1.1, l.2.1⟩ : Quiver.Total V) = e
  refine Quiver.Total.ext h hright ?_
  exact hhom.trans (by
    exact eqRec_heq (φ := fun z : V => z ⟶ e.right) h.symm e.hom)
end FiniteGraphFreeGroup
