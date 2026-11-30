-- Prove2me | solution 1 for BKAR.Forest.boundarySupportOrderTreeFiber_eq_zero_of_order_toFinset_ne_edges
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T09:50:01.523685+00:00
-- url     : https://prove2.me/submissions/83a8bb43-6f59-4ce4-9081-dbda5a73307e

import Definitions.hex_bf.hex_f8.Def_BKAR_OrderedAssembly_AllBranchesFiberBridge_FollowOrder
import Definitions.hex_0f.hex_11.Def_BKAR_OrderedAssembly_AllBranchesFiberBridge_Core
import Theorems.hex_d7.hex_5c.Thm_BKAR_Forest_ActiveExtension_activeEdges_card_lt
import Theorems.hex_53.hex_74.Thm_BKAR_Forest_EdgeExtension_activeEdges_card_lt
import Theorems.hex_b4.hex_3e.Thm_BKAR_Forest_OrderedGrowth_branchIntegralAux_nil
import Theorems.hex_fe.hex_9d.Thm_BKAR_Forest_OrderedGrowth_branchIntegral_nil
import Theorems.hex_01.hex_64.Thm_BKAR_Forest_OrderedGrowth_branchIntegrand_nil
import Theorems.hex_8b.hex_7f.Thm_BKAR_Forest_OrderedGrowth_derivativeOrder_nil
import Theorems.hex_15.hex_58.Thm_BKAR_Forest_OrderedGrowth_params_cons_cons
import Theorems.hex_63.hex_43.Thm_BKAR_Forest_OrderedGrowth_params_cons_nil
import Theorems.hex_10.hex_86.Thm_BKAR_Forest_OrderedGrowth_params_nil
import Theorems.hex_17.hex_1c.Thm_BKAR_Forest_OrderedGrowth_support_edges
import Theorems.hex_a8.hex_1a.Thm_BKAR_Forest_TerminalGrowth_support_edges
import Theorems.hex_3e.hex_e8.Thm_BKAR_Forest_boundarySupportOrderTreeFiber_def
import Theorems.hex_49.hex_e8.Thm_BKAR_Forest_boundarySupportOrderTreeFiber_eq_zero_of_activeEdges_eq_empty
import Theorems.hex_2b.hex_83.Thm_BKAR_Forest_emptyActiveEdge_val
import Theorems.hex_0d.hex_dc.Thm_BKAR_Forest_localBoundarySupportOrderContribution_def
import Theorems.hex_3e.hex_f0.Thm_BKAR_Forest_paramValue_of_mem
import Theorems.hex_9b.hex_8f.Thm_BKAR_Forest_pathMin_cons
import Theorems.hex_4f.hex_c1.Thm_BKAR_Forest_pathMin_nil
import Theorems.hex_85.hex_af.Thm_BKAR_Forest_support_edges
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
attribute [local simp] BKAR.Forest.OrderedGrowth.branchIntegralAux_nil
attribute [local simp] BKAR.Forest.OrderedGrowth.branchIntegral_nil
attribute [local simp] BKAR.Forest.OrderedGrowth.branchIntegrand_nil
attribute [local simp] BKAR.Forest.OrderedGrowth.derivativeOrder_nil
attribute [local simp] BKAR.Forest.OrderedGrowth.params_cons_cons
attribute [local simp] BKAR.Forest.OrderedGrowth.params_cons_nil
attribute [local simp] BKAR.Forest.OrderedGrowth.params_nil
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



set_option autoImplicit false
noncomputable section
open BKAR
open BKAR.Forest
variable {V : Type*} [Fintype V] [DecidableEq V]
namespace BKAR.Forest
theorem _root_.solution
    (choices : ActiveExtensionChoice V) :
    ∀ (n : Nat) (F : Forest V) (pref : List (Edge V))
      (prefixTs : List ℝ) (top : ℝ) (I : ForestIndex V)
      (order : List (Edge V)) (ρ : (Edge V → ℝ) → ℝ),
      F.activeEdges.card ≤ n →
      pref.toFinset = F.edges →
      order.toFinset ≠ I.edges →
      boundarySupportOrderTreeFiber choices F pref prefixTs top
        I order ρ = 0
  | 0, F, pref, prefixTs, top, I, order, ρ, hle, _hpref, _hI => by
      have hcard : F.activeEdges.card = 0 :=
        Nat.eq_zero_of_le_zero hle
      have hF : F.activeEdges = ∅ :=
        Finset.card_eq_zero.mp hcard
      exact boundarySupportOrderTreeFiber_eq_zero_of_activeEdges_eq_empty
        choices F pref prefixTs top I order ρ hF
  | n + 1, F, pref, prefixTs, top, I, order, ρ, hle, hpref, hI => by
      rw [boundarySupportOrderTreeFiber_def]
      have hlocal :
          localBoundarySupportOrderContribution choices F pref prefixTs top
            I order ρ = 0 := by
        rw [localBoundarySupportOrderContribution_def]
        rw [Finset.filter_eq_empty_iff.mpr]
        · exact Finset.sum_empty
        · intro e _ he
          apply hI
          rw [← he.2]
          rw [← he.1]
          rw [Forest.support_edges]
          rw [List.toFinset_append, (choices F e).extension.edges_eq, hpref]
          simp
      rw [hlocal, zero_add]
      apply Finset.sum_eq_zero
      intro e _
      have hchild_le :
          (choices F e).forest.activeEdges.card ≤ n := by
        have hlt :
            (choices F e).forest.activeEdges.card <
              F.activeEdges.card :=
          (choices F e).activeEdges_card_lt
        exact Nat.lt_succ_iff.mp (hlt.trans_le hle)
      have hprefChild :
          (pref ++ [e.val]).toFinset = (choices F e).forest.edges := by
        rw [List.toFinset_append, (choices F e).extension.edges_eq, hpref]
        simp
      have hzero :
          ∀ t : ℝ,
            boundarySupportOrderTreeFiber choices
              (choices F e).forest (pref ++ [e.val])
              (prefixTs ++ [t]) t I order ρ = 0 := by
        intro t
        exact
          solution
            choices n (choices F e).forest (pref ++ [e.val])
            (prefixTs ++ [t]) t I order ρ hchild_le hprefChild hI
      rw [show
          (fun t : ℝ =>
            boundarySupportOrderTreeFiber choices
              (choices F e).forest (pref ++ [e.val])
              (prefixTs ++ [t]) t I order ρ) = fun _ => 0 by
        funext t
        exact hzero t]
      simp
end BKAR.Forest
