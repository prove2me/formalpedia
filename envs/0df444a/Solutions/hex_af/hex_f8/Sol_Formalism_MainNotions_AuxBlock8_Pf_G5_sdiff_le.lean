-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.G5.sdiff_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T19:38:57.444135+00:00
-- url     : https://prove2.me/submissions/228e2109-8083-4362-b69b-683b420d34d0

import Definitions.hex_59.hex_77.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeRpowNegLevelLe
import Definitions.hex_2f.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_DfcHigh
import Theorems.hex_84.hex_67.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_dropI_nonneg
import Theorems.hex_74.hex_d6.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_mem_candF
import Theorems.hex_2c.hex_fe.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_cand_of_mem
import Theorems.hex_4d.hex_9e.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_lp_nonneg
import Theorems.hex_02.hex_a8.Thm_Formalism_MainNotions_AuxBlock8_Pf_G5_not_singular_of_central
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
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
theorem _root_.solution (X : Inst D L) (K : Consts) {a b : HH D → ℤ}
    (hSig : ∀ p, Cand D L K p → 0 ≤ Sig X K a b p)
    (A3 A4 PS : Finset ℕ) (badf : ℕ → ℝ)
    (hA3 : ∀ p : ℕ, p.Prime → IsResidueClassZero D p → (p : ℝ) < L.sc.X' →
      (addOrderOf (hP D p) : ℝ) < L.sc.x ^ (L.sc.eps / 4) → p ∈ A3)
    (hA4 : ∀ p : ℕ, p.Prime → (p : ℝ) < L.sc.X' → InBand D K L.sc p → p ∈ A4)
    (hPS : ∀ p, Cand D L K p → p ∈ PS)
    (hbad : ∀ p, Cand D L K p →
      ((D.host.TT \ D.host.TT.filter (fun t => X.bs (stepP D p) t ∈ goodReps X p)).card : ℝ) ≤ badf p)
    (hbad0 : ∀ p, 0 ≤ badf p) (p : ℕ) (hp : p.Prime) (hc0 : IsResidueClassZero D p) :
    Real.log p / p * ((D.host.TT \ TTP X K a b p).card : ℝ) ≤
      (if p ∈ A3 then Real.log p / p else 0) * (D.host.TT.card : ℝ) +
      (if p ∈ A4 then Real.log p / p else 0) * (D.host.TT.card : ℝ) +
      (if p ∈ PS then Real.log p / p * badf p else 0) +
      (if p ∈ candF D L K then Real.log p / p * (2 * dropI X K a b p + 4 * Sig X K a b p) else 0) * (D.host.TT.card : ℝ) := by
  classical
  have hlp := lp_nonneg p
  have hN : (0 : ℝ) ≤ (D.host.TT.card : ℝ) := Nat.cast_nonneg _
  have t3 : 0 ≤ (if p ∈ A3 then Real.log p / p else 0) * (D.host.TT.card : ℝ) := by
    split_ifs <;> positivity
  have t4 : 0 ≤ (if p ∈ A4 then Real.log p / p else 0) * (D.host.TT.card : ℝ) := by
    split_ifs <;> positivity
  have t2 : 0 ≤ (if p ∈ PS then Real.log p / p * badf p else 0) := by
    split_ifs
    · exact mul_nonneg hlp (hbad0 p)
    · exact le_rfl
  have t8 : 0 ≤ (if p ∈ candF D L K then Real.log p / p * (2 * dropI X K a b p + 4 * Sig X K a b p) else 0) *
      (D.host.TT.card : ℝ) := by
    split_ifs with hc
    · have := hSig p (cand_of_mem hc)
      have := dropI_nonneg X K a b p
      positivity
    · simp
  have hall : ((D.host.TT \ TTP X K a b p).card : ℝ) ≤ (D.host.TT.card : ℝ) := by
    exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  have hall' := mul_le_mul_of_nonneg_left hall hlp
  by_cases hX : (p : ℝ) < L.sc.X'
  · by_cases ho : (addOrderOf (hP D p) : ℝ) < L.sc.x ^ (L.sc.eps / 4)
    · rw [if_pos (hA3 p hp hc0 hX ho)] at t3 ⊢
      linarith
    · by_cases hb : L.sc.p0 D.R.k ≤ (p : ℝ) ∧ InBand D K L.sc p
      · rw [if_pos (hA4 p hp hX hb.2)] at t4 ⊢
        linarith
      · have hC : Cand D L K p := ⟨hp, hX, hc0, not_lt.1 ho, fun h1 h2 => hb ⟨h1, h2⟩⟩
        have hs := hSig p hC
        by_cases hd : Sig X K a b p ≤ L.sc.x ^ (-L.sc.eps)
        · have hVV : VV X K a b p = goodReps X p := by unfold VV; rw [if_pos ⟨hC, hd⟩]
          have hT : TTP X K a b p = D.host.TT.filter (fun t => X.bs (stepP D p) t ∈ goodReps X p) := by
            unfold TTP
            rw [if_neg (by
              intro h
              rcases h with h | h
              · exact not_singular_of_central hc0 h
              · linarith), hVV]
          rw [hT, if_pos (hPS p hC)] at *
          have := mul_le_mul_of_nonneg_left (hbad p hC) hlp
          linarith
        · have hdI : dropI X K a b p = 1 := by unfold dropI; rw [if_pos (not_le.1 hd)]
          rw [if_pos (mem_candF hC), hdI] at t8 ⊢
          have : Real.log p / p * (D.host.TT.card : ℝ) ≤
              Real.log p / p * (2 * 1 + 4 * Sig X K a b p) * (D.host.TT.card : ℝ) := by
            have h1 : Real.log p / p ≤ Real.log p / p * (2 * 1 + 4 * Sig X K a b p) := by nlinarith
            exact mul_le_mul_of_nonneg_right h1 hN
          linarith
  · have hT : TTP X K a b p = D.host.TT := by
      unfold TTP
      rw [if_pos (Or.inr (not_lt.1 hX))]
    rw [hT, Finset.sdiff_self, Finset.card_empty, Nat.cast_zero, mul_zero]
    linarith
end Formalism.MainNotions.AuxBlock8.Pf.G5
