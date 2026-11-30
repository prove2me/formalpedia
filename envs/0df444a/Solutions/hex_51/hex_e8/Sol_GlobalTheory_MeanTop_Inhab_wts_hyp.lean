-- Prove2me | solution 1 for GlobalTheory.MeanTop.Inhab.wts_hyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:48:29.874276+00:00
-- url     : https://prove2.me/submissions/1a365005-aacb-45f5-9ca1-b1e54d2afe4f

import Mathlib
import Definitions.hex_0d.hex_31.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_SlopeBoundOfConditionsWithErrorForFrames
import Definitions.hex_33.hex_a2.Def_Formalism_SharpRestriction_Divisibility_WeightThresholdDefs
import Definitions.hex_05.hex_0d.Def_P2M_Def_Formalism_LocalRingCardinality_DataParams__2f04736ecd6a9218
import Definitions.hex_8c.hex_ab.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsLimDeg
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_31.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DividedWeightUnique
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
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
open Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.L2.Indef.Tree NumberField
noncomputable section
open GlobalTheory GlobalTheory.MeanTop GlobalTheory.MeanTop.Inhab
open Filter Topology
namespace GlobalTheory.MeanTop.Inhab
theorem _root_.solution (ι : Type) (N kc p T Dd c0 G V : ℕ) (b : ℝ) (h1 : 1 ≤ kc) (h2 : kc < p) (h3 : p < N) (h4 : N - p < p)
    (hT : 4 * Dd + 4 ≤ T) (hG1 : 4 * (c0 + 2 * N + T + Dd + 1) + 1 ≤ G) (hG2 : 24 * N * T + 1 ≤ G)
    (hG3 : (T + Dd + 2) * (T + Dd + 2 + 2 * N) ≤ G)
    (hV : 4 * ((2 * N + c0 + (T + Dd + 1) * G * N + N) + (T + Dd + 1) * G * N + c0 + 2 * N) + 20 * N * T ≤ V)
    (hb : (((T + Dd + 1) * G * N + (T + Dd + 1) * V + 6 * N + 2 * c0 : ℕ) : ℝ) ≤ 2 * b) :
    (wts ι N kc p T Dd c0 G V b).Hyp := by
  have hG0 : (1 : ℤ) ≤ G := by omega
  have hGM : (G : ℤ) ≤ ((T : ℤ) + Dd + 1) * G := by nlinarith [Int.natCast_nonneg T, Int.natCast_nonneg Dd]
  have hVM : (0 : ℤ) ≤ ((T : ℤ) + Dd + 1) * V := by positivity
  have hmain : ∀ a : Fin N, |(((T : ℤ) + Dd + 1) * G - 1) * ((kc : ℤ) - 1 - (a : ℕ))| ≤ ((T : ℤ) + Dd + 1) * G * N := by
    intro a
    have ha := a.isLt
    rw [abs_mul]
    apply mul_le_mul
    · rw [abs_le]; constructor <;> linarith
    · rw [abs_le]; constructor <;> omega
    · exact abs_nonneg _
    · linarith
  refine ⟨h1, h2, h3, h4, by simp [wts], ?_, hT, ⟨?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro τ a ha
    simp only [wts] at ha ⊢
    have e1 : ¬ kc ≤ (a : ℕ) := by omega
    have e2 : ¬ p ≤ (a : ℕ) := by omega
    have e3 : (kc : ℤ) - 1 - (a : ℕ) = 0 := by omega
    simp [e1, e2, e3]
  · simp only [wts]; have : (4 * ((c0 : ℤ) + 2 * N + T + Dd + 1) + 1 ≤ G) := by exact_mod_cast hG1
    linarith
  · simp only [wts]; have : (24 * (N : ℤ) * T + 1 ≤ G) := by exact_mod_cast hG2
    linarith
  · intro τ a ha
    simp only [wts] at ha ⊢
    have hm := abs_le.mp (hmain a)
    have : |(((T : ℤ) + Dd + 1) * G - 1) * ((kc : ℤ) - 1 - (a : ℕ)) -
        (if kc ≤ (a : ℕ) then ((T : ℤ) + Dd + 1) * V else 0) - (if p ≤ (a : ℕ) then 2 * (N : ℤ) + c0 else 0) +
        ((T : ℤ) + Dd + 1) * V| ≤ 2 * N + c0 + ((T : ℤ) + Dd + 1) * G * N + N := by
      rw [if_pos ha, abs_le]
      have := Int.natCast_nonneg N
      have := Int.natCast_nonneg c0
      split_ifs <;> constructor <;> linarith [hm.1, hm.2]
    exact_mod_cast this
  · intro τ a ha
    simp only [wts] at ha ⊢
    have e1 : ¬ kc ≤ (a : ℕ) := by omega
    have e2 : ¬ p ≤ (a : ℕ) := by omega
    have hm := abs_le.mp (hmain a)
    simp only [if_neg e1, if_neg e2, sub_zero]
    refine ⟨mul_nonneg (by linarith) (by omega), ?_⟩
    exact_mod_cast hm.2
  · intro τ
    simp only [wts]
    have h : (4 * ((2 * N + c0 + (T + Dd + 1) * G * N + N) + (T + Dd + 1) * G * N + c0 + 2 * N) + 20 * N * T : ℝ) ≤ V := by
      exact_mod_cast hV
    have h' : (V : ℝ) ≤ ((T : ℝ) + Dd + 1) * V := by
      nlinarith [Nat.cast_nonneg (α := ℝ) T, Nat.cast_nonneg (α := ℝ) Dd, Nat.cast_nonneg (α := ℝ) V]
    push_cast
    linarith
  · intro τ a c hc
    simp only [wts]
    have hc' : ((c : ℕ) : ℤ) = (a : ℕ) + 1 := by exact_mod_cast hc
    have h : ((T : ℤ) + Dd + 2) * ((T : ℤ) + Dd + 2 + 2 * N) ≤ G := by exact_mod_cast hG3
    have := Int.natCast_nonneg N
    have := Int.natCast_nonneg c0
    rw [hc']
    have e : (((T : ℤ) + Dd + 1) * G - 1) * ((kc : ℤ) - 1 - (a : ℕ)) =
      (((T : ℤ) + Dd + 1) * G - 1) * ((kc : ℤ) - 1 - ((a : ℕ) + 1)) + (((T : ℤ) + Dd + 1) * G - 1) := by ring
    rw [e]
    refine ⟨fun _ => ?_, fun _ => ?_, fun _ => ?_⟩ <;> split_ifs <;> first | (exfalso; omega) | linarith
  · intro τ a
    simp only [wts]
    have hm := abs_le.mp (hmain a)
    have : |(((T : ℤ) + Dd + 1) * G - 1) * ((kc : ℤ) - 1 - (a : ℕ)) -
        (if kc ≤ (a : ℕ) then ((T : ℤ) + Dd + 1) * V else 0) - (if p ≤ (a : ℕ) then 2 * (N : ℤ) + c0 else 0)| + c0 + 4 * N
        ≤ ((T : ℤ) + Dd + 1) * G * N + ((T : ℤ) + Dd + 1) * V + 6 * N + 2 * c0 := by
      have := Int.natCast_nonneg N
      have := Int.natCast_nonneg c0
      have : |(((T : ℤ) + Dd + 1) * G - 1) * ((kc : ℤ) - 1 - (a : ℕ)) -
        (if kc ≤ (a : ℕ) then ((T : ℤ) + Dd + 1) * V else 0) - (if p ≤ (a : ℕ) then 2 * (N : ℤ) + c0 else 0)|
        ≤ ((T : ℤ) + Dd + 1) * G * N + ((T : ℤ) + Dd + 1) * V + 2 * N + c0 := by
        rw [abs_le]
        split_ifs <;> constructor <;> linarith [hm.1, hm.2]
      linarith
    have h2 : ((|(((T : ℤ) + Dd + 1) * G - 1) * ((kc : ℤ) - 1 - (a : ℕ)) -
        (if kc ≤ (a : ℕ) then ((T : ℤ) + Dd + 1) * V else 0) - (if p ≤ (a : ℕ) then 2 * (N : ℤ) + c0 else 0)| + c0 + 4 * N : ℤ) : ℝ)
        ≤ ((((T : ℤ) + Dd + 1) * G * N + ((T : ℤ) + Dd + 1) * V + 6 * N + 2 * c0 : ℤ) : ℝ) := by exact_mod_cast this
    rw [Int.cast_add, Int.cast_add, Int.cast_abs] at h2
    push_cast at h2 hb ⊢
    linarith
end GlobalTheory.MeanTop.Inhab
