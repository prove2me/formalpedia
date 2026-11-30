-- Prove2me | solution 1 for V7.Stage4AboveTwoFinalTrial.fullShape_operational_contract
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T13:45:59.137937+00:00
-- url     : https://prove2.me/submissions/451adad9-a8fb-45c2-b908-920af7ceaa69

import Definitions.hex_45.hex_1f.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Ledger
import Definitions.hex_c0.hex_25.Def_V7_Proofs_Stage4AboveTwoFinalTrial_Contract
import Theorems.hex_d6.hex_12.Thm_O3_Stage2RouteD_dualityMap_zero
import Theorems.hex_a1.hex_42.Thm_O3_lpNorm_neg
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
import Theorems.hex_f1.hex_ab.Thm_O3_lpPower_neg
import Theorems.hex_ea.hex_cb.Thm_O3_lpPower_zero
import Theorems.hex_cf.hex_31.Thm_O3_pairing_neg_left
import Theorems.hex_b2.hex_5a.Thm_O3_pairing_neg_right
import Theorems.hex_d1.hex_74.Thm_V7_Stage3BelowTwoS3F_alpha_row
import Theorems.hex_bf.hex_d2.Thm_V7_Stage3BelowTwoS3F_chainChecks_length
import Theorems.hex_96.hex_39.Thm_V7_Stage3BelowTwoS3F_coeffB_zero
import Theorems.hex_c8.hex_5c.Thm_V7_Stage3BelowTwoS3F_coeffC_zero
import Theorems.hex_07.hex_27.Thm_V7_Stage3BelowTwoS3F_dualQ_zero
import Theorems.hex_fc.hex_c6.Thm_V7_Stage3BelowTwoS3F_dualR_zero
import Theorems.hex_2d.hex_54.Thm_V7_Stage3BelowTwoS3F_dual_dynamics
import Theorems.hex_46.hex_48.Thm_V7_Stage3BelowTwoS3F_increment_at
import Theorems.hex_4f.hex_73.Thm_V7_Stage3BelowTwoS3F_increment_of_lt
import Theorems.hex_46.hex_4a.Thm_V7_Stage3BelowTwoS3F_phaseTwoObs_zero
import Theorems.hex_85.hex_ec.Thm_V7_Stage3BelowTwoS3F_primalState_zero
import Theorems.hex_99.hex_b4.Thm_V7_Stage3BelowTwoS3F_primal_dynamics
import Theorems.hex_9c.hex_86.Thm_V7_Stage3BelowTwoS3F_weight_at
import Theorems.hex_67.hex_34.Thm_V7_Stage3BelowTwoS3F_weight_of_lt
import Theorems.hex_58.hex_ab.Thm_V7_Stage4AboveTwoFinalTrial_alpha_row
import Theorems.hex_39.hex_77.Thm_V7_Stage4AboveTwoFinalTrial_coeffB_zero
import Theorems.hex_5e.hex_23.Thm_V7_Stage4AboveTwoFinalTrial_coeffC_zero
import Theorems.hex_b3.hex_fb.Thm_V7_Stage4AboveTwoFinalTrial_dualQ_zero
import Theorems.hex_4d.hex_61.Thm_V7_Stage4AboveTwoFinalTrial_dualR_zero
import Theorems.hex_0b.hex_3a.Thm_V7_Stage4AboveTwoFinalTrial_dual_dynamics
import Theorems.hex_74.hex_c3.Thm_V7_Stage4AboveTwoFinalTrial_etaD_pos
import Theorems.hex_b9.hex_98.Thm_V7_Stage4AboveTwoFinalTrial_etaF_pos
import Theorems.hex_80.hex_a7.Thm_V7_Stage4AboveTwoFinalTrial_fullShape_accounting
import Theorems.hex_ff.hex_63.Thm_V7_Stage4AboveTwoFinalTrial_fullShape_calls_le
import Theorems.hex_09.hex_e7.Thm_V7_Stage4AboveTwoFinalTrial_fullShape_kinds
import Theorems.hex_ed.hex_65.Thm_V7_Stage4AboveTwoFinalTrial_fullShape_ledger
import Theorems.hex_c6.hex_70.Thm_V7_Stage4AboveTwoFinalTrial_increment_at
import Theorems.hex_11.hex_4f.Thm_V7_Stage4AboveTwoFinalTrial_increment_of_lt
import Theorems.hex_96.hex_d4.Thm_V7_Stage4AboveTwoFinalTrial_one_le_nD
import Theorems.hex_63.hex_e9.Thm_V7_Stage4AboveTwoFinalTrial_one_le_nF
import Theorems.hex_2a.hex_89.Thm_V7_Stage4AboveTwoFinalTrial_phaseTwoObs_zero
import Theorems.hex_d0.hex_87.Thm_V7_Stage4AboveTwoFinalTrial_primalState_zero
import Theorems.hex_9b.hex_1d.Thm_V7_Stage4AboveTwoFinalTrial_primal_dynamics
import Theorems.hex_6a.hex_8a.Thm_V7_Stage4AboveTwoFinalTrial_weight_at
import Theorems.hex_5c.hex_7c.Thm_V7_Stage4AboveTwoFinalTrial_weight_of_lt
attribute [local simp] O3.Stage2RouteD.dualityMap_zero
attribute [local simp] O3.lpNorm_neg
attribute [local simp] O3.lpNorm_zero
attribute [local simp] O3.lpPower_neg
attribute [local simp] O3.lpPower_zero
attribute [local simp] O3.pairing_neg_left
attribute [local simp] O3.pairing_neg_right
attribute [local simp] V7.Stage3BelowTwoS3F.alpha_row
attribute [local simp] V7.Stage3BelowTwoS3F.chainChecks_length
attribute [local simp] V7.Stage3BelowTwoS3F.coeffB_zero
attribute [local simp] V7.Stage3BelowTwoS3F.coeffC_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualQ_zero
attribute [local simp] V7.Stage3BelowTwoS3F.dualR_zero
attribute [local simp] V7.Stage3BelowTwoS3F.increment_at
attribute [local simp] V7.Stage3BelowTwoS3F.increment_of_lt
attribute [local simp] V7.Stage3BelowTwoS3F.phaseTwoObs_zero
attribute [local simp] V7.Stage3BelowTwoS3F.primalState_zero
attribute [local simp] V7.Stage3BelowTwoS3F.weight_at
attribute [local simp] V7.Stage3BelowTwoS3F.weight_of_lt
attribute [local simp] V7.Stage4AboveTwoFinalTrial.alpha_row
attribute [local simp] V7.Stage4AboveTwoFinalTrial.coeffB_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.coeffC_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.dualQ_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.dualR_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.increment_at
attribute [local simp] V7.Stage4AboveTwoFinalTrial.increment_of_lt
attribute [local simp] V7.Stage4AboveTwoFinalTrial.phaseTwoObs_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.primalState_zero
attribute [local simp] V7.Stage4AboveTwoFinalTrial.weight_at
attribute [local simp] V7.Stage4AboveTwoFinalTrial.weight_of_lt



set_option autoImplicit true
open V7 V7.Stage4AboveTwoFinalTrial
namespace V7.Stage4AboveTwoFinalTrial
theorem _root_.solution (hp : 2 < p) (heps : 0 < eps)
    (hM : 0 < M) (hD : 0 < D)
    (hcached : cached.observation = oracle.observe x0)
    (hshape : FullShape p eps M D x0 oracle report m₁ m₂) :
    AboveTrialOperationalContract p eps M D x0 cached oracle report
      (shapeWitness p eps M D x0 oracle m₁ m₂) := by
  have hnf := one_le_nF hp heps hM hD
  have hnd := one_le_nD hp heps hM hD
  have hef := etaF_pos hp
  have hed := etaD_pos hp heps hM hD
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_, ?_, ?_, rfl,
    primal_dynamics p (etaF p) (nF p eps M D) hp hef hnf _ 0,
    rfl, rfl, dualQ_zero _ _ _ _,
    dual_dynamics p (etaD p eps M D) (nD p eps M D) hp hed hnd _,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, fullShape_kinds hshape,
    fullShape_ledger hcached hshape, fullShape_accounting hshape,
    fullShape_calls_le hshape⟩
  · intro k hk
    exact weight_of_lt hk
  · exact weight_at
  · intro k hk
    exact weight_of_lt hk
  · exact weight_at
  · dsimp [shapeWitness]
    cases hshape <;> omega
  · dsimp [shapeWitness]
    cases hshape <;> omega
  · intro hm₂
    dsimp [shapeWitness] at hm₂ ⊢
    cases hshape <;> simp_all
  · intro k hk
    rfl
  · dsimp [shapeWitness]
    cases hshape <;>
      simp [phaseOneNewTrace, phaseTwoNewTrace, phaseOneObs, phaseOneState,
        phaseTwoObs, phaseTwoCenter, primalData, dualData]
  · intro terminal hout
    cases hshape with
    | primalSuccess m hm0 hmn hsmall hprior =>
        injection hout with heq
        subst terminal
        exact Or.inr ⟨rfl, hm0, rfl⟩
    | primalScale m hm0 hmn hprior hlarge hfail => cases hout
    | dualSuccess m hm0 hmn hP hQ hsmall =>
        injection hout with heq
        subst terminal
        exact Or.inl ⟨hm0, rfl⟩
    | dualScale m hm0 hmn hP hQ hlarge hfail => cases hout
    | radius hP hQ hlarge => cases hout
  · intro terminal hout
    cases hshape with
    | primalSuccess m hm0 hmn hsmall hprior => cases hout
    | primalScale m hm0 hmn hprior hlarge hfail => cases hout
    | dualSuccess m hm0 hmn hP hQ hsmall => cases hout
    | dualScale m hm0 hmn hP hQ hlarge hfail => cases hout
    | radius hP hQ hlarge =>
        injection hout with heq
        subst terminal
        exact ⟨rfl, rfl, rfl⟩
end V7.Stage4AboveTwoFinalTrial
