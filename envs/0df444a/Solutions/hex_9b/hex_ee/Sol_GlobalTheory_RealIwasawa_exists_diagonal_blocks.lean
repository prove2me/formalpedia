-- Prove2me | solution 1 for GlobalTheory.RealIwasawa.exists_diagonal_blocks
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T03:39:17.132283+00:00
-- url     : https://prove2.me/submissions/b1802274-eaa6-4b47-b2dd-f6604398ebb0

import Mathlib
import Definitions.hex_bf.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsGaugeAll
import Definitions.hex_bb.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_ExistsUnitaryCommMulEqOfGram
import Definitions.hex_56.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompositionUnitaryIsotropicFlag
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
open Matrix Finset
noncomputable section
open GlobalTheory GlobalTheory.RealIwasawa
open Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas
variable {A : Type*} [Ring A]
namespace GlobalTheory.RealIwasawa
theorem _root_.solution (P : ℕ → A) (h0 : P 0 = 0) (hl : ∀ i k, i ≤ k → P i * P k = P i)
    (hr : ∀ i k, i ≤ k → P k * P i = P i) (p q : A) (hqp : q * p = 1) (hp : ∀ i, P i * p * P i = p * P i)
    (hq : ∀ i, P i * q * P i = q * P i) (a : ℕ) :
    ∃ α β : A, β * α = P a ∧ (∀ i, P i * α = α * P i) ∧ (∀ i, P i * β = β * P i) ∧ α * P a = α ∧ β * P a = β ∧
      ∀ i < a, P i * ((p - α) * P (i + 1)) = (p - α) * P (i + 1) := by
  let Q : ℕ → A := fun i => P (i + 1) - P i
  have hQP : ∀ i k, Q i * P k = if i < k then Q i else 0 := fun i k => by
    simp only [Q, sub_mul]
    split_ifs with h
    · rw [hl _ _ h, hl _ _ h.le]
    · rw [hr k (i + 1) (by omega), hr k i (by omega), sub_self]
  have hPQ : ∀ i k, P k * Q i = if i < k then Q i else 0 := fun i k => by
    simp only [Q, mul_sub]
    split_ifs with h
    · rw [hr _ _ h, hr _ _ h.le]
    · rw [hl k (i + 1) (by omega), hl k i (by omega), sub_self]
  have hQQ : ∀ i k, Q i * Q k = if i = k then Q i else 0 := fun i k => by
    have : Q i * Q k = Q i * P (k + 1) - Q i * P k := by simp only [Q, mul_sub]
    rw [this, hQP, hQP]
    split_ifs <;> first | omega | simp
  have hc : ∀ (x : A) k, P k * ∑ i ∈ range a, Q i * x * Q i = (∑ i ∈ range a, Q i * x * Q i) * P k := fun x k => by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_assoc, ← mul_assoc, hPQ, mul_assoc _ (Q i) (P k), hQP]
    split_ifs <;> simp
  have ht : ∀ x : A, (∑ i ∈ range a, Q i * x * Q i) * P a = ∑ i ∈ range a, Q i * x * Q i := fun x => by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [mul_assoc _ (Q i), hQP, if_pos (Finset.mem_range.1 hi)]
  have hs : ∀ (x : A) k, k < a → (∑ i ∈ range a, Q i * x * Q i) * Q k = Q k * x * Q k := fun x k hk => by
    rw [Finset.sum_mul, Finset.sum_eq_single k]
    · rw [mul_assoc _ (Q k), hQQ, if_pos rfl]
    · intro i _ hik
      rw [mul_assoc _ (Q i), hQQ, if_neg hik, mul_zero]
    · intro h; exact absurd (Finset.mem_range.2 hk) h
  have hz : ∀ x : A, (∀ i, P i * x * P i = x * P i) → ∀ i, Q i * x * P i = 0 := fun x hx i => by
    rw [mul_assoc, ← hx, ← mul_assoc, ← mul_assoc, hQP, if_neg (lt_irrefl _), zero_mul, zero_mul]
  refine ⟨∑ i ∈ range a, Q i * p * Q i, ∑ i ∈ range a, Q i * q * Q i, ?_, hc p, hc q, ht p, ht q, fun i hi => ?_⟩
  · have := Finset.sum_range_sub P a
    rw [h0, sub_zero] at this
    rw [← this, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [← mul_assoc, ← mul_assoc, hs q i (Finset.mem_range.1 hi)]
    have e1 : Q i * q * Q i = Q i * q * P (i + 1) := by
      conv_lhs => rw [show Q i * q * Q i = Q i * q * P (i + 1) - Q i * q * P i by simp only [Q, mul_sub]]
      rw [hz q hq, sub_zero]
    have e2 : P (i + 1) * p * Q i = p * Q i := by
      have : Q i = P (i + 1) * Q i := by rw [hPQ, if_pos (Nat.lt_succ_self i)]
      rw [this, ← mul_assoc, hp, mul_assoc]
    rw [e1, mul_assoc (Q i * q), mul_assoc (Q i * q), e2, mul_assoc, ← mul_assoc q, hqp, one_mul, hQQ, if_pos rfl]
  · have e0 : ∀ x : A, x * P (i + 1) = x * Q i + x * P i := fun x => by simp only [Q, mul_sub, sub_add_cancel]
    have e1 : P i * ((∑ i ∈ range a, Q i * p * Q i) * P (i + 1)) = (∑ i ∈ range a, Q i * p * Q i) * P i := by
      rw [← mul_assoc, hc, mul_assoc, hl _ _ (Nat.le_succ i)]
    have e2 : p * P (i + 1) = Q i * p * Q i + P i * (p * P (i + 1)) := by
      have : Q i * p * P (i + 1) = Q i * p * Q i := by rw [e0, hz p hp, add_zero]
      rw [← this, ← mul_assoc, ← add_mul, ← add_mul]
      simp only [Q, sub_add_cancel, hp]
    rw [sub_mul, mul_sub, e1, e0 (∑ i ∈ range a, Q i * p * Q i), hs p i hi]
    conv_rhs => rw [e2]
    abel
end GlobalTheory.RealIwasawa
