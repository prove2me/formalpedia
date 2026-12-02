-- Prove2me | solution 1 for FiniteGraphFreeGroup.graphCover_total_eq_of_costar_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T14:06:57.965539+00:00
-- url     : https://prove2.me/submissions/46fe39b4-4454-4690-9379-16e69feb794f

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
    (x : graphCoverVertex root)
    (e f : Quiver.Total (graphCoverVertex root))
    (he : e.right = x) (hf : f.right = x)
    (hcostar : (⟨e.left, he ▸ e.hom⟩ : Quiver.Costar x) =
      ⟨f.left, hf ▸ f.hom⟩) : e = f := by
  have hleft : e.left = f.left := congrArg Sigma.fst hcostar
  have hhom := (Sigma.ext_iff.mp hcostar).2
  change (he ▸ e.hom) ≍ (hf ▸ f.hom) at hhom
  have hecast : he ▸ e.hom ≍ e.hom := by
    exact eqRec_heq (φ := fun z : graphCoverVertex root => e.left ⟶ z)
      he e.hom
  have hfcast : hf ▸ f.hom ≍ f.hom := by
    exact eqRec_heq (φ := fun z : graphCoverVertex root => f.left ⟶ z)
      hf f.hom
  exact Quiver.Total.ext hleft (he.trans hf.symm)
    (hecast.symm.trans (hhom.trans hfcast))
end FiniteGraphFreeGroup
