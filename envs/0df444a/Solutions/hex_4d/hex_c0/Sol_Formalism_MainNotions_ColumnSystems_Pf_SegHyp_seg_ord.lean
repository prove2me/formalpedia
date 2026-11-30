-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.SegHyp.seg_ord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T20:17:20.113488+00:00
-- url     : https://prove2.me/submissions/6ceadd51-1c89-4cab-8349-5e9fb14d42af

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_9b.hex_cd.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_TopDegreeLeTwoB
import Theorems.hex_93.hex_a5.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_p0
import Theorems.hex_21.hex_e1.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_top_ord
import Theorems.hex_72.hex_a1.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_dig
import Theorems.hex_13.hex_9a.Thm_Formalism_MainNotions_ColumnSystems_Pf_SegHyp_oplus
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {s r : ℕ}
variable {p : ℕ} {S : SegData s} {b' de be aS Q : ℝ}
namespace Formalism.MainNotions.ColumnSystems.Pf
namespace SegHyp
theorem _root_.solution (H : SegHyp p S b' de be aS Q) {aTop : Fin s → ℕ} {b : SegBlock s r}
    (hK : Kept p r S aTop b) :
    (blockOrd p S b : ℝ) ≤ (∑ i : Fin s, min (S.bTop i : ℝ) (aS / (p : ℝ) ^ (S.d i))) +
      ((s : ℝ) + 1) * (30 * Rerr p r S b' Q) := by
  have hp5 : (5 : ℝ) ≤ p := H.p0
  have hp0 : (0 : ℝ) < p := by linarith
  have hb0 := H.bpos
  have hLa := H.La0
  have hr0 : (0 : ℝ) < (r : ℝ) + 1 := by positivity
  have ha0 : (0 : ℝ) ≤ (S.a : ℝ) := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
  have hQ0 : 0 ≤ Q := by
    have h1 := H.Q
    have h2 : (0 : ℝ) ≤ (p : ℝ) ^ S.G := by positivity
    linarith
  have hinv : (p : ℝ)⁻¹ ≤ 1 / 5 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) hp5
  have hA0 : 0 ≤ (S.a : ℝ) / (p : ℝ) ^ 2 := by positivity
  have hB0 : 0 ≤ b' / p := div_nonneg hb0.le hp0.le
  have hC0 : 0 ≤ S.La * S.a / ((p : ℝ) * ((r : ℝ) + 1)) :=
    div_nonneg (mul_nonneg hLa ha0) (mul_nonneg hp0.le hr0.le)
  have hD0 : 0 ≤ S.La * b' / ((r : ℝ) + 1) := div_nonneg (mul_nonneg hLa hb0.le) hr0.le
  have hE0 : 0 ≤ ((r : ℝ) + 1) * Q := mul_nonneg hr0.le hQ0
  have i1 : b' / (p : ℝ) ^ 2 = (b' / p) * (p : ℝ)⁻¹ := by
    simp only [div_eq_mul_inv, sq, mul_inv]
    ring
  have i2 : S.La * b' / ((p : ℝ) * ((r : ℝ) + 1)) = (S.La * b' / ((r : ℝ) + 1)) * (p : ℝ)⁻¹ := by
    simp only [div_eq_mul_inv, mul_inv]
    ring
  have j1 := mul_le_mul_of_nonneg_left hinv hB0
  have j2 := mul_le_mul_of_nonneg_left hinv hD0
  have hEt : errTop p r S b' ≤ 4 * (b' / p) + S.La * S.a / ((p : ℝ) * ((r : ℝ) + 1)) +
      4 * (S.La * b' / ((r : ℝ) + 1)) := by
    unfold errTop
    rw [i1, i2]
    linarith
  have i3 : (S.La / ((r : ℝ) + 1) + 4 / (p : ℝ) ^ 2) * ((s : ℝ) * (2 * (S.a : ℝ) / p)) =
      (s : ℝ) * (2 * (S.La * S.a / ((p : ℝ) * ((r : ℝ) + 1))) +
        8 * (((S.a : ℝ) / (p : ℝ) ^ 2) * (p : ℝ)⁻¹)) := by
    simp only [div_eq_mul_inv, sq, mul_inv]
    ring
  have j3 := mul_le_mul_of_nonneg_left hinv hA0
  have k3a : 2 * (S.La * S.a / ((p : ℝ) * ((r : ℝ) + 1))) +
      8 * (((S.a : ℝ) / (p : ℝ) ^ 2) * (p : ℝ)⁻¹) ≤
      2 * (S.La * S.a / ((p : ℝ) * ((r : ℝ) + 1))) + 2 * ((S.a : ℝ) / (p : ℝ) ^ 2) := by
    linarith
  have k3 := mul_le_mul_of_nonneg_left k3a hs0
  have hOB := H.oplus b
  rw [i3] at hOB
  have hi : ∀ i : Fin s, ((S.P p i * oEff S b i + (∑ c : Fin (r + 1), if (c : ℕ) = 0 then 0 else b.rz i c) +
      b.ry i 0 : ℕ) : ℝ) ≤ min (S.bTop i : ℝ) (aS / (p : ℝ) ^ (S.d i)) +
      (errTop p r S b' + 2 * (((r : ℝ) + 1) * Q)) := by
    intro i
    have h1 := H.top_ord hK i
    have h2 := H.dig hK i
    have hP' : ((S.P p i : ℕ) : ℝ) = (p : ℝ) ^ (S.G - S.d i) := by simp [SegData.P]
    have e : ((S.P p i * oEff S b i + (∑ c : Fin (r + 1), if (c : ℕ) = 0 then 0 else b.rz i c) +
        b.ry i 0 : ℕ) : ℝ) = (p : ℝ) ^ (S.G - S.d i) * (oEff S b i : ℝ) +
        (((∑ c : Fin (r + 1), if (c : ℕ) = 0 then 0 else b.rz i c) + b.ry i 0 : ℕ) : ℝ) := by
      rw [← hP', add_assoc, Nat.cast_add, Nat.cast_mul]
    rw [e]
    linarith
  have hsum := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) => hi i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hO : (b.oPlus : ℝ) ≤ Oplus p r S b := by
    have h := hK
    unfold Kept at h
    exact h.2.2.2
  have hsE := mul_le_mul_of_nonneg_left hEt hs0
  have m1 := mul_nonneg hs0 hA0
  have m2 := mul_nonneg hs0 hB0
  have m3 := mul_nonneg hs0 hC0
  have m4 := mul_nonneg hs0 hD0
  have m5 := mul_nonneg hs0 hE0
  unfold blockOrd Rerr
  rw [Nat.cast_add, Nat.cast_sum]
  linarith [hsum, hO, hOB, k3, hsE, hA0, hB0, hC0, hD0, hE0, m1, m2, m3, m4, m5]
end SegHyp
end Formalism.MainNotions.ColumnSystems.Pf
