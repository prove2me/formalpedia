-- Prove2me | solution 1 for Formalism.MainNotions.AuxBlock8.Pf.gain_bound_at_of_star
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T08:18:37.711137+00:00
-- url     : https://prove2.me/submissions/2d38b3ab-0434-4a44-ab8d-1088458b0acd

import Definitions.hex_1d.hex_b8.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_TsumTruncatedShiftLe
import Definitions.hex_65.hex_5a.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_NotSingularOfCentral
import Theorems.hex_ef.hex_29.Thm_Formalism_MainNotions_AuxBlock8_Pf_dl_nonneg
import Theorems.hex_ff.hex_ff.Thm_Formalism_MainNotions_AuxBlock8_Pf_VV_subset_reps
import Theorems.hex_9a.hex_a1.Thm_Formalism_MainNotions_AuxBlock8_Pf_fl_nonneg
import Theorems.hex_54.hex_2e.Thm_Formalism_MainNotions_AuxBlock8_Pf_sum_dl_add_ep_le
import Theorems.hex_ac.hex_aa.Thm_Formalism_MainNotions_AuxBlock8_Pf_lo_nonneg
import Theorems.hex_5c.hex_1a.Thm_Formalism_MainNotions_AuxBlock8_Pf_card_lifts
import Theorems.hex_4d.hex_f4.Thm_Formalism_MainNotions_AuxBlock8_Pf_noop
import Theorems.hex_0c.hex_3a.Thm_Formalism_MainNotions_AuxBlock8_Pf_gain_bounds
import Theorems.hex_40.hex_b0.Thm_Formalism_MainNotions_AuxBlock8_Pf_excl_small_of_ge
import Theorems.hex_ea.hex_47.Thm_Formalism_MainNotions_AuxBlock8_Pf_not_excl_of_sg
import Theorems.hex_3f.hex_04.Thm_Formalism_MainNotions_AuxBlock8_Pf_not_singular_of_central
import Theorems.hex_30.hex_37.Thm_P2M_Formalism_MainNotions_AuxBlock8_Pf_hypothesis__ffd6c89908e4
import Theorems.hex_8c.hex_80.Thm_Formalism_MainNotions_AuxBlock8_Pf_sum_TTP_served
import Theorems.hex_26.hex_c5.Thm_Formalism_MainNotions_AuxBlock8_Pf_hP_ne_zero_of_cand
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_bf.hex_c9.Thm_Formalism_MainNotions_AuxBlock8_Pf_cand_of_VV_ne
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
open scoped Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.AuxBlock8 Formalism.MainNotions.AuxBlock8.Pf
variable {D : D7} {L : SizeData₂ D}
namespace Formalism.MainNotions.AuxBlock8.Pf
theorem _root_.solution (P : ParameterChoice' D L) (X : Inst D L) (K : Consts) (hK : K.Nonneg) (Ce C bo : ℝ) (hCe : 0 ≤ Ce)
    (hN : GainBoundConstants K Ce C bo)
    (h9 : ∀ p : ℕ, p.Prime → (p : ℝ) ≤ L.sc.X'' D.R.n →
      (X.ep p : ℝ) ≤ Ce * (D.R.f : ℝ) * (D.R.k : ℝ) ^ 2 * Real.logb p L.sc.a)
    (a b : HH D → ℤ) (hW : InWin L a b)
    (hStar : ∀ p, Cand D L K p → ∀ t0 ∈ goodReps X p, ∀ j ∈ SizeData₂.lifts D, StarAt X K C bo a b p j t0) :
    GainBoundAtPairUniform X K C bo a b := by
  intro p hp hcl hpX''
  refine ⟨fun j hj => gain_bounds P X K hK a b hW p hp j hj, ?_⟩
  have hC0 : 0 ≤ C := le_trans (by norm_num) hN.C3
  have hfl0 := fl_nonneg (D := D) L.sc C hC0 p hp
  have hm0 : (0 : ℝ) ≤ (D.R.m : ℝ) := Nat.cast_nonneg _
  have hm1 : (1 : ℝ) ≤ (D.R.m : ℝ) := by
    have := D.R.two_le_m
    exact_mod_cast (by omega : 1 ≤ D.R.m)
  have hgain0 : 0 ≤ ∑ j ∈ SizeData₂.lifts D, gainP X K a b p j :=
    Finset.sum_nonneg (fun j hj => (gain_bounds P X K hK a b hW p hp j hj).1)
  by_cases hVV : VV X K a b p = ∅
  · have htau : tauP X K a b p = 0 := by unfold tauP; rw [if_pos hVV]
    rw [htau, sub_zero]
    by_cases hfull : IsSg D p ∨ L.sc.X' ≤ (p : ℝ)
    · have hTTP : TTP X K a b p = D.host.TT := by unfold TTP; rw [if_pos hfull]
      rw [hTTP]
      by_cases hc : IsResidueClassZero D p ∧ hP D p = 0
      ·
        have hpX : L.sc.X' ≤ (p : ℝ) := hfull.resolve_left (not_singular_of_central p hc.1)
        have hlo := lo_nonneg P K hK Ce C bo hN p hp
        have h1 : ∑ j ∈ SizeData₂.lifts D, ∑ s ∈ D.host.TT, (askP X a b p j s - lo K L C bo p) ≤ 0 := by
          apply Finset.sum_nonpos
          intro j _
          apply Finset.sum_nonpos
          intro s hs
          rw [hypothesis₂ X a b hW p hp hpX hc.1 hc.2 j s hs]
          linarith
        have h2 := mul_nonneg hm0 hfl0
        linarith
      ·
        have hg : ∀ j, gainP X K a b p j = ∑ t0 ∈ reps X p, max (g0 X K a b p j t0) 0 := by
          intro j
          unfold gainP
          rw [if_neg (fun h => h.elim hc (fun h' => absurd hpX'' (not_le.2 h'))), hVV]
          simp
        simp only [hg]
        apply noop P X K hK Ce C bo hCe hN a b hW p hp (h9 p hp hpX'')
        intro j _ s hs e hx
        rcases hfull with hsg | hpX
        · exact absurd hx (not_excl_of_sg p hsg s e)
        · exact excl_small_of_ge X a b hW p hp hpX j s hs e hx
    ·
      have hTTP : TTP X K a b p = ∅ := by
        unfold TTP
        rw [if_neg hfull, hVV]
        simp
      rw [hTTP]
      simp only [Finset.sum_empty, Finset.sum_const_zero]
      have h2 := mul_nonneg hm0 hfl0
      linarith
  ·
    have hc := cand_of_VV_ne X K a b p hVV
    have hV : VV X K a b p = goodReps X p := by
      by_contra hne
      apply hVV
      unfold VV at hne ⊢
      split_ifs at hne ⊢ with h
      · exact absurd rfl hne
      · rfl
    have hnfull : ¬ (IsSg D p ∨ L.sc.X' ≤ (p : ℝ)) := by
      rintro (h | h)
      · exact not_singular_of_central p hc.2.2.1 h
      · exact absurd hc.2.1 (not_lt.2 h)
    have hTTP : TTP X K a b p = D.host.TT.filter (fun t => X.bs (stepP D p) t ∈ VV X K a b p) := by
      unfold TTP; rw [if_neg hnfull]
    set V := VV X K a b p with hVdef
    have htau : tauP X K a b p = (X.ep p : ℝ) + (D.R.m : ℝ) * ∑ t0 ∈ V,
        ((⌈tv X K a b p t0⌉₊ : ℝ) + (Dp K L p : ℝ) + 1) := by
      unfold tauP
      rw [if_neg hVV, Finset.mul_sum]
    have hgain : ∀ j ∈ SizeData₂.lifts D, ∑ t0 ∈ V, (gU X K a b p j t0 - Pr X K b p j t0) ≤ gainP X K a b p j := by
      intro j _
      unfold gainP
      rw [if_neg (fun h => h.elim (fun h' => hP_ne_zero_of_cand K p hc h'.2) (fun h' => absurd hpX'' (not_le.2 h')))]
      have h1 : ∑ t0 ∈ V, (gU X K a b p j t0 - Pr X K b p j t0) ≤
          ∑ t0 ∈ V, max (gU X K a b p j t0 - Pr X K b p j t0) (max (g0 X K a b p j t0) 0) :=
        Finset.sum_le_sum (fun t0 _ => le_max_left _ _)
      have h2 : 0 ≤ ∑ t0 ∈ reps X p \ V, max (g0 X K a b p j t0) 0 :=
        Finset.sum_nonneg (fun t0 _ => le_max_right _ _)
      linarith
    have hstar : ∀ j ∈ SizeData₂.lifts D, ∑ s ∈ TTP X K a b p, (askP X a b p j s - lo K L C bo p) ≤
        ∑ t0 ∈ V, (gU X K a b p j t0 - Pr X K b p j t0) + (∑ t0 ∈ V, dl X K p t0 -
          ∑ t0 ∈ V, ((⌈tv X K a b p t0⌉₊ : ℝ) + (Dp K L p : ℝ) + 1)) := by
      intro j hj
      rw [hTTP, sum_TTP_served, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro t0 ht0
      have := hStar p hc t0 (by rw [← hV]; exact ht0) j hj
      unfold StarAt at this
      linarith
    have h1 := Finset.sum_le_sum hstar
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, card_lifts] at h1
    have h2 := Finset.sum_le_sum hgain
    have h3 := sum_dl_add_ep_le X K hK Ce C bo hCe hN p hp (h9 p hp hpX'')
    have h4 : ∑ t0 ∈ V, dl X K p t0 ≤ ∑ t0 ∈ reps X p, dl X K p t0 :=
      Finset.sum_le_sum_of_subset_of_nonneg (VV_subset_reps X K a b p) (fun t0 _ _ => dl_nonneg X K hK p hp t0)
    have hep : (0 : ℝ) ≤ (X.ep p : ℝ) := Nat.cast_nonneg _
    have h5 : (X.ep p : ℝ) + (D.R.m : ℝ) * ∑ t0 ∈ V, dl X K p t0 ≤ (D.R.m : ℝ) * fl D L.sc C p := by
      have h6 : (D.R.m : ℝ) * (∑ t0 ∈ V, dl X K p t0 + (X.ep p : ℝ)) ≤ (D.R.m : ℝ) * fl D L.sc C p :=
        mul_le_mul_of_nonneg_left (by linarith) hm0
      nlinarith
    rw [htau]
    nlinarith
end Formalism.MainNotions.AuxBlock8.Pf
