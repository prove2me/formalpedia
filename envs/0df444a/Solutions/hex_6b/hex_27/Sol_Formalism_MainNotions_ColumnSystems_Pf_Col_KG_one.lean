-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.Col.KG_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:07:28.427898+00:00
-- url     : https://prove2.me/submissions/8a13cf04-aacd-4a9e-8fae-b48174dfcb74

import Definitions.hex_5b.hex_d8.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_CanonicalTranslateJetIdentity
import Definitions.hex_b5.hex_06.Def_Formalism_SharpRestriction_GrowthBounds_FrobeniusPaths_EqEmptyIffSplit
import Mathlib
import Definitions.hex_22.hex_5d.Def_Formalism_SharpRestriction_GrowthBounds_StandardPolynomials_KGShift
import Theorems.hex_2d.hex_f1.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_zero
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_79.hex_8a.Thm_Formalism_MainNotions_LemmaBAlt_B2_KG_eq
import Theorems.hex_91.hex_6b.Thm_Formalism_MainNotions_LemmaBAlt_B2_KG_rise_pos
import Theorems.hex_61.hex_4f.Thm_Formalism_MainNotions_LemmaBAlt_B2_Ord_zero
import Theorems.hex_5d.hex_1b.Thm_Formalism_MainNotions_LemmaBAlt_HomD_zero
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
noncomputable section
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.CovariantDegrees Formalism.MainNotions.LemmaBAlt Formalism.MainNotions.LemmaBAlt.B2
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf Formalism.MainNotions.ColumnSystems.Pf.Col
variable {n : ℕ} {P : Type} [CommRing P]
namespace Formalism.MainNotions.ColumnSystems.Pf.Col
theorem _root_.solution (c : ℤ) (ν : ℕ → ℤ) (h0 : ν 0 = 0) (hm : ∀ t, ν t ≤ ν (t + 1)) (hs : ℕ → ℕ)
    (hhs : ∀ t, hs t = if c ≤ ν t then 1 else 0) (x : ℕ → Fin 1 → P) :
    ∀ t, KG c hs x t (if 1 ≤ c ∧ c ≤ ν t then {0} else ∅) = ∏ i ∈ range t, if ν i < c ∧ c ≤ ν (i + 1) then x i 0 else 1
  | 0 => by
    have : ¬ (1 ≤ c ∧ c ≤ ν 0) := by rw [h0]; omega
    rw [if_neg this]
    show extOne ∅ = _
    simp [extOne]
  | t + 1 => by
    have ih := solution c ν h0 hm hs hhs x t
    have hnn : ∀ t, 0 ≤ ν t := by
      intro t
      induction t with
      | zero => rw [h0]
      | succ t iht => exact le_trans iht (hm t)
    rw [Finset.prod_range_succ, ← ih]
    by_cases h1 : c ≤ ν t
    · have h2 : c ≤ ν (t + 1) := le_trans h1 (hm t)
      have e : hs t = hs (t + 1) := by rw [hhs, hhs, if_pos h1, if_pos h2]
      have hn : ¬ (ν t < c ∧ c ≤ ν (t + 1)) := by omega
      rw [KG_eq e, if_neg hn, mul_one]
      by_cases hc : 1 ≤ c
      · rw [if_pos ⟨hc, h2⟩, if_pos ⟨hc, h1⟩]
      · rw [if_neg (fun h => hc h.1), if_neg (fun h => hc h.1)]
    · by_cases h2 : c ≤ ν (t + 1)
      · have hc : 1 ≤ c := by have := hnn t; omega
        have e : hs t < hs (t + 1) := by rw [hhs, hhs, if_neg h1, if_pos h2]; omega
        have hp1 : 1 ≤ c ∧ c ≤ ν (t + 1) := ⟨hc, h2⟩
        have hn2 : ¬ (1 ≤ c ∧ c ≤ ν t) := fun h => h1 h.2
        have hp3 : ν t < c ∧ c ≤ ν (t + 1) := ⟨by omega, h2⟩
        rw [KG_rise_pos hc e, if_pos hp1, if_neg hn2, if_pos hp3]
        unfold wedgeR
        simp [mul_comm, Finset.filter_singleton]
      · have e : hs t = hs (t + 1) := by rw [hhs, hhs, if_neg h1, if_neg h2]
        have hn : ¬ (ν t < c ∧ c ≤ ν (t + 1)) := fun h => h2 h.2
        have hn1 : ¬ (1 ≤ c ∧ c ≤ ν (t + 1)) := fun h => h2 h.2
        have hn2 : ¬ (1 ≤ c ∧ c ≤ ν t) := fun h => h1 h.2
        rw [KG_eq e, if_neg hn, if_neg hn1, if_neg hn2, mul_one]
end Formalism.MainNotions.ColumnSystems.Pf.Col
