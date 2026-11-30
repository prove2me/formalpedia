-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_proof_048721d1c844
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:05:37.045147+00:00
-- url     : https://prove2.me/submissions/9522b7bf-5bff-458c-bf28-d7ee53cba648

import Mathlib
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_61.hex_6a.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_Stokes
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_de.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PWeightCocycle
import Theorems.hex_5b.hex_9b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_ite_eq_tupleOfList_replicate_e64959fc755c
import Theorems.hex_40.hex_40.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_core_be858ea49524
import Theorems.hex_95.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_WeightCocycle_zero_case_cc5d80371234
import Theorems.hex_4c.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_coefWeight_smooth_e60ff7c5822c
import Theorems.hex_a0.hex_7f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_coefRefForm_isPotential_e4932769e814
import Theorems.hex_0f.hex_d4.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_coefForm___9e4542cf41b5
import Theorems.hex_41.hex_e7.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Family_coefForm_isPotential_6f26276b2952
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
import Theorems.hex_f8.hex_97.Thm_ReciprocityTheory_AnForm_M_st_smooth_continuous
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Finset
open ReciprocityTheory.AnForm.M
noncomputable section
open WeightCocycle
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace WeightCocycle
theorem _root_.solution : WeightCocycle.Statement := by
  intro X _ _ _ D A F a ha x t t' ht ht'
  have hu := F.coefWeight_smooth x ht
  have hv := F.coefWeight_smooth x ht'
  cases D with
  | zero =>
    simp only [Family.weightEnergy, zero_add, Finset.sum_range_one]
    exact zero_case A _ _ _ (st_smooth_continuous A hu) (st_smooth_continuous A hv)
  | succ e =>
    have key := core A (F.coefRefForm a x) (F.coefForm a x t) (F.coefForm a x t')
      (F.coefWeight x t) (F.coefWeight x t') (F.coefRefForm_isPotential ha x)
      (F.coefForm_isPotential ha x ht) (F.coefForm_isPotential ha x ht') hu hv
      (F.coefForm_φ a x t) (F.coefForm_φ a x t')
    have e1 : ∀ s : ℝ, F.Admissible s → F.weightEnergy a x s = ∑ k ∈ range (e + 1 + 1),
        mInt A (tupleOfList (e + 1) (List.replicate k (F.coefForm a x s) ++
          List.replicate (e + 1 - k) (F.coefRefForm a x))) (F.coefWeight x s) := by
      intro s _
      refine Finset.sum_congr rfl fun k hk => ?_
      rw [mem_range] at hk
      rw [ite_eq_tupleOfList_replicate _ _ (by omega)]
    have e2 : ∀ k ∈ range (e + 1 + 1), mInt A (F.mixedProduct a x t t' k)
        (fun p => F.coefWeight x t p - F.coefWeight x t' p) =
        mInt A (tupleOfList (e + 1) (List.replicate k (F.coefForm a x t) ++
          List.replicate (e + 1 - k) (F.coefForm a x t'))) (fun p => F.coefWeight x t p - F.coefWeight x t' p) := by
      intro k hk
      rw [mem_range] at hk
      unfold Family.mixedProduct
      rw [ite_eq_tupleOfList_replicate _ _ (by omega)]
    rw [e1 t ht, e1 t' ht', Finset.sum_congr rfl e2]
    exact key
end WeightCocycle
end GroundTheory.Heights₂.Heights.AnalyticLimit
