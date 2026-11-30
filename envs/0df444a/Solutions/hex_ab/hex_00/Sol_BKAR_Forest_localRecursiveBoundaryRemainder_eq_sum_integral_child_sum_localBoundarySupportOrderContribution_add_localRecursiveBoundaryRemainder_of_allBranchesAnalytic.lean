-- Prove2me | solution 1 for BKAR.Forest.localRecursiveBoundaryRemainder_eq_sum_integral_child_sum_localBoundarySupportOrderContribution_add_localRecursiveBoundaryRemainder_of_allBranchesAnalytic
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-26T09:55:39.775855+00:00
-- url     : https://prove2.me/submissions/72af109b-3844-4c4b-bd88-e83e93161643

import Definitions.hex_20.hex_d4.Def_BKAR_OrderedAssembly_AllBranchesRegrouping
import Definitions.hex_19.hex_4d.Def_BKAR_OrderedAssembly_AllBranchesTelescoping
import Theorems.hex_1b.hex_54.Thm_BKAR_Forest_localRecursiveBoundaryRemainder_def
import Theorems.hex_04.hex_40.Thm_BKAR_Forest_allBranchesAnalytic_child_activeEdges_card
import Theorems.hex_b4.hex_3e.Thm_BKAR_Forest_OrderedGrowth_branchIntegralAux_nil
import Theorems.hex_fe.hex_9d.Thm_BKAR_Forest_OrderedGrowth_branchIntegral_nil
import Theorems.hex_01.hex_64.Thm_BKAR_Forest_OrderedGrowth_branchIntegrand_nil
import Theorems.hex_8b.hex_7f.Thm_BKAR_Forest_OrderedGrowth_derivativeOrder_nil
import Theorems.hex_15.hex_58.Thm_BKAR_Forest_OrderedGrowth_params_cons_cons
import Theorems.hex_63.hex_43.Thm_BKAR_Forest_OrderedGrowth_params_cons_nil
import Theorems.hex_10.hex_86.Thm_BKAR_Forest_OrderedGrowth_params_nil
import Theorems.hex_2b.hex_83.Thm_BKAR_Forest_emptyActiveEdge_val
import Theorems.hex_3e.hex_f0.Thm_BKAR_Forest_paramValue_of_mem
import Theorems.hex_9b.hex_8f.Thm_BKAR_Forest_pathMin_cons
import Theorems.hex_4f.hex_c1.Thm_BKAR_Forest_pathMin_nil
import Theorems.hex_1d.hex_9e.Thm_BKAR_Forest_sum_integral_allBranchesBoundaryExpansion_child_eq_sum_localBoundarySupportOrderContribution_add_sum_integral_child_sum_of_allBranchesAnalytic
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
    (choices : ActiveExtensionChoice V)
    (F : Forest V) (pref : List (Edge V)) (prefixTs : List ℝ)
    (top : ℝ) (ρ : (Edge V → ℝ) → ℝ)
    (hpref : pref.toFinset = F.edges) (hnodup : pref.Nodup)
    (hanalytic :
      allBranchesAnalytic choices F.activeEdges.card
        F pref prefixTs top ρ) :
    localRecursiveBoundaryRemainder choices F pref prefixTs top ρ =
      Finset.sum F.activeEdges.attach
        (fun e => ∫ t in 0..top,
          (Finset.sum (Finset.univ : Finset (ForestIndex V))
            (fun I => Finset.sum (edgeSetOrders I.edges)
              (fun order =>
                localBoundarySupportOrderContribution choices
                  (choices F e).forest (pref ++ [e.val])
                  (prefixTs ++ [t]) t I order ρ)) +
            localRecursiveBoundaryRemainder choices
              (choices F e).forest (pref ++ [e.val])
              (prefixTs ++ [t]) t ρ)) := by
  rw [localRecursiveBoundaryRemainder_def]
  apply Finset.sum_congr rfl
  intro e _
  apply intervalIntegral.integral_congr
  intro t ht
  have hprefChild :
      (pref ++ [e.val]).toFinset = (choices F e).forest.edges := by
    rw [List.toFinset_append, (choices F e).extension.edges_eq, hpref]
    simp
  have hnodupChild : (pref ++ [e.val]).Nodup := by
    rw [List.nodup_append]
    refine ⟨hnodup, List.nodup_singleton e.val, ?_⟩
    intro a ha b hb hab
    rw [List.mem_singleton] at hb
    subst b
    subst a
    have he_mem : e.val ∈ F.edges := by
      rw [← hpref]
      exact List.mem_toFinset.mpr ha
    exact (choices F e).extension.new_not_mem he_mem
  have hsplit :=
    sum_integral_allBranchesBoundaryExpansion_child_eq_sum_localBoundarySupportOrderContribution_add_sum_integral_child_sum_of_allBranchesAnalytic
      choices (choices F e).forest (pref ++ [e.val]) (prefixTs ++ [t])
      t ρ hprefChild hnodupChild
      (allBranchesAnalytic.child_activeEdges_card choices F e pref prefixTs
        top ρ hanalytic ht)
  simpa [localRecursiveBoundaryRemainder_def] using hsplit
end BKAR.Forest
