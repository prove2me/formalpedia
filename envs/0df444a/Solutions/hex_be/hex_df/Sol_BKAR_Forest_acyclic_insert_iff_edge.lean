-- Prove2me | solution 1 for BKAR.Forest.acyclic_insert_iff_edge
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T08:22:43.282122+00:00
-- url     : https://prove2.me/submissions/988d1f33-fb8d-4226-83c9-820188e8e2d9

import Mathlib.Analysis.Calculus.Deriv.Prod
import Definitions.hex_e1.hex_e9.Def_BKAR_PartialDeriv
import Definitions.hex_c5.hex_4e.Def_BKAR_Differential
import Theorems.hex_2b.hex_83.Thm_BKAR_Forest_emptyActiveEdge_val
import Theorems.hex_66.hex_60.Thm_BKAR_Edge_left_ne_right
import Theorems.hex_16.hex_5c.Thm_BKAR_ForestIndex_ext
import Theorems.hex_e2.hex_e9.Thm_BKAR_Forest_acyclic_insert_iff
import Theorems.hex_3e.hex_f0.Thm_BKAR_Forest_paramValue_of_mem
import Theorems.hex_9b.hex_8f.Thm_BKAR_Forest_pathMin_cons
import Theorems.hex_4f.hex_c1.Thm_BKAR_Forest_pathMin_nil
import Theorems.hex_2e.hex_ca.Thm_BKAR_edgeBasis_self
import Theorems.hex_9d.hex_68.Thm_BKAR_mixedPartialList_cons
import Theorems.hex_d5.hex_49.Thm_BKAR_mixedPartialList_cons_apply
import Theorems.hex_80.hex_79.Thm_BKAR_mixedPartialList_nil
import Theorems.hex_04.hex_42.Thm_BKAR_mixedPartialList_nil_apply
import Theorems.hex_d1.hex_35.Thm_BKAR_updateCoord_same_value
import Theorems.hex_82.hex_90.Thm_BKAR_updateCoord_self
import Theorems.hex_b2.hex_59.Thm_BKAR_updateCoord_update_same
attribute [local simp] BKAR.Forest.paramValue_of_mem
attribute [local simp] BKAR.Forest.pathMin_cons
attribute [local simp] BKAR.Forest.pathMin_nil
attribute [local simp] BKAR.edgeBasis_self
attribute [local simp] BKAR.mixedPartialList_cons
attribute [local simp] BKAR.mixedPartialList_cons_apply
attribute [local simp] BKAR.mixedPartialList_nil
attribute [local simp] BKAR.mixedPartialList_nil_apply
attribute [local simp] BKAR.updateCoord_same_value
attribute [local simp] BKAR.updateCoord_self
attribute [local simp] BKAR.updateCoord_update_same


attribute [local simp] BKAR.Forest.emptyActiveEdge_val

set_option autoImplicit false
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace BKAR.Forest
theorem _root_.solution (F : Forest V) {e : Edge V}
    (he : e ∉ F.edges) :
    IsAcyclicEdgeSet (insert e F.edges) ↔
      ¬ F.inSameComponent e.left e.right := by
  have hmk : Edge.mk e.left e.right e.left_ne_right = e := by
    apply Subtype.ext
    rw [Edge.mk_val, e.mk_left_right_eq]
  have hnotmk : Edge.mk e.left e.right e.left_ne_right ∉ F.edges := by
    rw [hmk]
    exact he
  simpa [hmk] using F.acyclic_insert_iff e.left_ne_right hnotmk
end BKAR.Forest
