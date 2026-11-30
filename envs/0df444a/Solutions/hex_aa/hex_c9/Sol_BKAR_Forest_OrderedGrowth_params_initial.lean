-- Prove2me | solution 1 for BKAR.Forest.OrderedGrowth.params_initial
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T08:32:02.76363+00:00
-- url     : https://prove2.me/submissions/ef7b04da-8387-4699-b24b-65ca7ed0d879

import Definitions.hex_d6.hex_33.Def_BKAR_OrderedSimplex
import Definitions.hex_d3.hex_5e.Def_BKAR_OrderedParams
import Theorems.hex_10.hex_86.Thm_BKAR_Forest_OrderedGrowth_params_nil
import Theorems.hex_63.hex_43.Thm_BKAR_Forest_OrderedGrowth_params_cons_nil
import Theorems.hex_15.hex_58.Thm_BKAR_Forest_OrderedGrowth_params_cons_cons
import Theorems.hex_16.hex_5c.Thm_BKAR_ForestIndex_ext
import Theorems.hex_e3.hex_ae.Thm_BKAR_Forest_EdgeExtension_extendParam_old
import Theorems.hex_4e.hex_ee.Thm_BKAR_Forest_EdgeExtension_old_mem
import Theorems.hex_69.hex_76.Thm_BKAR_Forest_OrderedGrowth_initial_edges_subset_edges
import Theorems.hex_2b.hex_83.Thm_BKAR_Forest_emptyActiveEdge_val
import Theorems.hex_3e.hex_f0.Thm_BKAR_Forest_paramValue_of_mem
import Theorems.hex_9b.hex_8f.Thm_BKAR_Forest_pathMin_cons
import Theorems.hex_4f.hex_c1.Thm_BKAR_Forest_pathMin_nil
import Theorems.hex_9f.hex_7c.Thm_BKAR_OrderedSimplexParams_tail
import Theorems.hex_2e.hex_ca.Thm_BKAR_edgeBasis_self
import Theorems.hex_9d.hex_68.Thm_BKAR_mixedPartialList_cons
import Theorems.hex_d5.hex_49.Thm_BKAR_mixedPartialList_cons_apply
import Theorems.hex_80.hex_79.Thm_BKAR_mixedPartialList_nil
import Theorems.hex_04.hex_42.Thm_BKAR_mixedPartialList_nil_apply
import Theorems.hex_02.hex_f8.Thm_BKAR_orderedSimplexIntegralAux_cons
import Theorems.hex_36.hex_13.Thm_BKAR_orderedSimplexIntegralAux_nil
import Theorems.hex_df.hex_0e.Thm_BKAR_orderedSimplexIntegral_cons
import Theorems.hex_ed.hex_34.Thm_BKAR_orderedSimplexIntegral_nil
import Theorems.hex_13.hex_91.Thm_BKAR_orderedSimplexParams_cons
import Theorems.hex_18.hex_6a.Thm_BKAR_orderedSimplexParams_nil
import Theorems.hex_d1.hex_35.Thm_BKAR_updateCoord_same_value
import Theorems.hex_82.hex_90.Thm_BKAR_updateCoord_self
import Theorems.hex_b2.hex_59.Thm_BKAR_updateCoord_update_same
attribute [local simp] BKAR.Forest.emptyActiveEdge_val
attribute [local simp] BKAR.Forest.paramValue_of_mem
attribute [local simp] BKAR.Forest.pathMin_cons
attribute [local simp] BKAR.Forest.pathMin_nil
attribute [local simp] BKAR.edgeBasis_self
attribute [local simp] BKAR.mixedPartialList_cons
attribute [local simp] BKAR.mixedPartialList_cons_apply
attribute [local simp] BKAR.mixedPartialList_nil
attribute [local simp] BKAR.mixedPartialList_nil_apply
attribute [local simp] BKAR.orderedSimplexIntegralAux_cons
attribute [local simp] BKAR.orderedSimplexIntegralAux_nil
attribute [local simp] BKAR.orderedSimplexIntegral_cons
attribute [local simp] BKAR.orderedSimplexIntegral_nil
attribute [local simp] BKAR.orderedSimplexParams_cons
attribute [local simp] BKAR.orderedSimplexParams_nil
attribute [local simp] BKAR.updateCoord_same_value
attribute [local simp] BKAR.updateCoord_self
attribute [local simp] BKAR.updateCoord_update_same


attribute [local simp] BKAR.Forest.OrderedGrowth.params_nil
attribute [local simp] BKAR.Forest.OrderedGrowth.params_cons_nil
attribute [local simp] BKAR.Forest.OrderedGrowth.params_cons_cons

set_option autoImplicit false
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
open BKAR.Forest.OrderedGrowth
variable {F G : Forest V} {e : Edge V} {order : List (Edge V)}
namespace BKAR.Forest.OrderedGrowth
theorem _root_.solution (h : OrderedGrowth F order G)
    (u : F.EdgeParam → ℝ) (ts : List ℝ) (e : F.EdgeParam) :
    h.params u ts ⟨e.val, h.initial_edges_subset_edges e.property⟩ = u e := by
  induction h generalizing ts with
  | nil F =>
      rw [show (⟨e.val, (OrderedGrowth.nil F).initial_edges_subset_edges
          e.property⟩ : F.EdgeParam) = e from Subtype.ext rfl]
      rfl
  | cons step tail ih =>
      cases ts with
      | nil =>
          rw [params_cons_nil]
          rw [show ⟨e.val, (OrderedGrowth.cons step tail).initial_edges_subset_edges
              e.property⟩ =
              ⟨e.val, tail.initial_edges_subset_edges (step.old_mem e.property)⟩
              from Subtype.ext rfl]
          rw [ih (step.extendParam u 0) []
            ⟨e.val, step.old_mem e.property⟩]
          rw [step.extendParam_old u 0 e.property]
      | cons t ts =>
          rw [params_cons_cons]
          rw [show ⟨e.val, (OrderedGrowth.cons step tail).initial_edges_subset_edges
              e.property⟩ =
              ⟨e.val, tail.initial_edges_subset_edges (step.old_mem e.property)⟩
              from Subtype.ext rfl]
          rw [ih (step.extendParam u t) ts
            ⟨e.val, step.old_mem e.property⟩]
          rw [step.extendParam_old u t e.property]
end BKAR.Forest.OrderedGrowth
