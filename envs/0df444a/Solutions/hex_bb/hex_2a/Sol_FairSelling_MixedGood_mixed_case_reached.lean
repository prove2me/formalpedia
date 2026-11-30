-- Prove2me | solution 1 for FairSelling.MixedGood.mixed_case_reached
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T03:46:16.383834+00:00
-- url     : https://prove2.me/submissions/581d7785-1671-4ca0-b580-1cdb6631f59d

import Mathlib
import Definitions.hex_ee.hex_d2.Def_RequestProject_TPSSefxPhaseImp
import Definitions.hex_f5.hex_c7.Def_RequestProject_TPSSefxMixedExample
import Theorems.hex_7b.hex_60.Thm_FairSelling_MixedGood_mixed_expensive
import Theorems.hex_df.hex_87.Thm_FairSelling_MixedGood_mixed_not_pure
import Theorems.hex_1f.hex_81.Thm_FairSelling_MixedGood_empty_pool
import Theorems.hex_c0.hex_57.Thm_FairSelling_MixedGood_empty_served
import Theorems.hex_f1.hex_a2.Thm_FairSelling_MixedGood_empty_bank
import Theorems.hex_07.hex_5d.Thm_FairSelling_MixedGood_mixed_Qc_pos
import Theorems.hex_c7.hex_9d.Thm_FairSelling_ChargeTPS_CStage_toStage_bundle
import Theorems.hex_71.hex_30.Thm_FairSelling_ChargeTPS_CStage_toStage_cash
import Theorems.hex_f8.hex_8f.Thm_FairSelling_ChargeTPS_CStage_toStage_served
import Theorems.hex_98.hex_ca.Thm_FairSelling_PhaseTPS_PStage_toCStage_bank
import Theorems.hex_bc.hex_d4.Thm_FairSelling_PhaseTPS_PStage_toCStage_bundle
import Theorems.hex_63.hex_39.Thm_FairSelling_PhaseTPS_PStage_toCStage_cash
import Theorems.hex_ab.hex_22.Thm_FairSelling_PhaseTPS_PStage_toCStage_resv
import Theorems.hex_a2.hex_db.Thm_FairSelling_PhaseTPS_PStage_toCStage_served
import Theorems.hex_6d.hex_1c.Thm_FairSelling_PhaseTPS_good_emptyPStage
import Theorems.hex_d5.hex_ea.Thm_FairSelling_restrictVal_mem
attribute [local simp] FairSelling.ChargeTPS.CStage.toStage_bundle
attribute [local simp] FairSelling.ChargeTPS.CStage.toStage_cash
attribute [local simp] FairSelling.ChargeTPS.CStage.toStage_served
attribute [local simp] FairSelling.PhaseTPS.PStage.toCStage_bank
attribute [local simp] FairSelling.PhaseTPS.PStage.toCStage_bundle
attribute [local simp] FairSelling.PhaseTPS.PStage.toCStage_cash
attribute [local simp] FairSelling.PhaseTPS.PStage.toCStage_resv
attribute [local simp] FairSelling.PhaseTPS.PStage.toCStage_served
attribute [local simp] FairSelling.restrictVal_mem



set_option autoImplicit true
open scoped BigOperators
open FairSelling
open FairSelling.MixedGood
namespace FairSelling.MixedGood
theorem _root_.solution (eps : ℝ) :
    (PhaseTPS.emptyPStage (Fin 3) 2).Good mv mp eps ∧
    (0 : Fin 2) ∉ (PhaseTPS.emptyPStage (Fin 3) 2).served ∧
    (0 : Fin 3) ∈ (PhaseTPS.emptyPStage (Fin 3) 2).pool ∧
    2 * GeneralTPS.thr mv mp 0 < mp 0 ∧
    ¬ PhaseTPS.PureGood mv mp (PhaseTPS.emptyPStage (Fin 3) 2).served 0 ∧
    (∀ F : Finset (Fin 3), F ⊆ (PhaseTPS.emptyPStage (Fin 3) 2).pool →
      (∀ x ∈ F, PhaseTPS.PureGood mv mp (PhaseTPS.emptyPStage (Fin 3) 2).served x) →
      (PhaseTPS.emptyPStage (Fin 3) 2).bank + ∑ x ∈ F, mp x
        < CfgTPS.Qc mv mp ((PhaseTPS.emptyPStage (Fin 3) 2).req mv mp eps) 0
            (∅ : Finset (Fin 3))) := by
  refine ⟨PhaseTPS.good_emptyPStage mv mp eps, by simp [empty_served], ?_,
    mixed_expensive, ?_, ?_⟩
  · rw [empty_pool]; exact Finset.mem_univ _
  · rw [empty_served]; exact mixed_not_pure 0
  · intro F _ hFpure
    have hFempty : F = ∅ := by
      refine Finset.eq_empty_of_forall_notMem (fun x hx => ?_)
      have := hFpure x hx
      rw [empty_served] at this
      exact mixed_not_pure x this
    rw [hFempty, empty_bank]
    simpa using mixed_Qc_pos eps
end FairSelling.MixedGood
