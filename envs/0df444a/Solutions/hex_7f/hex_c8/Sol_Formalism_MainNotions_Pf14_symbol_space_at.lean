-- Prove2me | solution 1 for Formalism.MainNotions.Pf14.symbol_space_at
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:47:52.268642+00:00
-- url     : https://prove2.me/submissions/a545aa57-9984-4712-aa2a-4c130e43a082

import Definitions.hex_28.hex_82.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_FramesOf
import Definitions.hex_05.hex_84.Def_Formalism_PolynomialDimension_FinalNum
import Definitions.hex_4a.hex_87.Def_Formalism_SharpRestriction_GrowthBounds_ScaleEdges_GainBoundAt
import Theorems.hex_8a.hex_88.Thm_Formalism_MainNotions_Pf14_hyps_basic
import Theorems.hex_45.hex_16.Thm_Formalism_MainNotions_Pf14_flatDeg_bounds
import Theorems.hex_b2.hex_de.Thm_Formalism_MainNotions_Pf14_alphaMax_le
import Theorems.hex_15.hex_15.Thm_Formalism_MainNotions_Pf14_letters_card_le
import Theorems.hex_46.hex_42.Thm_Formalism_MainNotions_Pf14_dist_le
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Pf14
open Formalism.MainNotions.G Formalism.MainNotions.SourceCleaning Formalism.MainNotions.G.WittFrameLocaliserOrders
set_option maxHeartbeats 800000
namespace Formalism.MainNotions.Pf14
theorem _root_.solution (D : Formalism.BasicNotions.D7) (CLa Ck Crk Cdeg : ℝ) (h26 : Formalism.MainNotions.SelectionLemmas.Conclusion2 D CLa Ck Crk Cdeg) :
    ∃ C₁ : ℝ, 1 ≤ C₁ ∧ ∀ C : ℝ, C₁ ≤ C →
    ∀ (p : ℕ) (W Qq O Kf : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] [Field Qq] [Algebra W Qq]
      [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field Kf] [Algebra O Kf]
      (ι : Qq →+* Kf) (σ : Qq ≃+* Qq) (j : W →+* O) (w : O)
      (n' m r : ℕ) [NeZero n'] (TT : Finset (Fin n')) (L₁ L₂ : ℕ) (de h x : ℝ)
      (lam0 : Fin n' → Fin (m + 1) → ℤ) (aT bT : Fin n' → ℤ) (a Y : ℝ) (cpp c0 Dp cStar : ℕ),
      UnramifiedQuadraticSetting p n' W Qq O Kf ι σ j w →
      Hyps C p n' m r TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar →
      ∀ (K : ℕ) [NeZero r] [NeZero K], m + 1 = r + K →
      ∀ F : Frames n' r, FramesOK TT L₁ L₂ (orbitWindowCount r de h x) (goodG' r de h x) F →
      ∀ E' : Fin n' → ℕ,
        (∀ t ∈ TT, E' t ≤ E0 p r (r + K) (orbitWindowCount r de h x) (goodG' r de h x) (cPrime n' r TT.card c0 cpp cStar)) →
        GainBoundAt CLa Crk Cdeg p n' O r K F (flatDeg lam0) L₁ (min (orbitWindowCount r de h x) (2 * TT.card))
          (mStar p F (r + K) (orbitWindowCount r de h x) (p ^ goodG' r de h x) (cPrime n' r TT.card c0 cpp cStar)) E' a Y
          ((p : ℝ) ^ goodG' r de h x) := by
  refine ⟨3041 + |Ck|, by linarith [abs_nonneg Ck], ?_⟩
  intro C hC p W Qq O Kf _ _ _ _ _ _ _ _ _ _ ι σ j w n' m r _ TT L₁ L₂ de h x lam0 aT bT a Y cpp c0 Dp cStar
    hS H K _ _ hk F hF E' hE
  have hC1 : 1 ≤ C := by linarith [abs_nonneg Ck]
  have hB := hyps_basic hC1 H
  have hF' := hF
  obtain ⟨hp, hr, hOrb, hNsq, hW, hrY, hLa, hNm, hL1, hDp, hcS, ha⟩ := H
  obtain ⟨_, _, _, h3G⟩ := hOrb
  obtain ⟨hTT, hV, hGap, _⟩ := hF
  have hm2 : 2 ≤ m := by have := hB.m_ge; omega
  have hGn : goodG' r de h x ≤ n' := by omega
  have hG1 : 1 ≤ goodG' r de h x := le_trans hB.one_le_depth_alt hB.depth_le_good_exponent
  have ha2 : (2 : ℝ) ≤ a := hB.two_le_a
  have hY2 : (2 : ℝ) ≤ Y := hB.two_le_Y
  unfold tableLineDegreeFive.La at hLa
  rw [hk] at hLa hL1 hNm ha
  set N1 := orbitWindowCount r de h x with hN1def
  set G' := goodG' r de h x with hG'def
  set Ns := min N1 (2 * TT.card) with hNsdef
  set cp := cPrime n' r TT.card c0 cpp cStar with hcpdef
  have hNsN1 : Ns ≤ N1 := min_le_left _ _
  have hNs2 : Ns ≤ 2 * TT.card := min_le_right _ _
  refine h26 p n' W Qq O Kf ι σ j w hS hp r K hr F (flatDeg lam0) L₁ N1 Ns
    (E0 p r (r + K) N1 G' cp) (mStar p F (r + K) N1 (p ^ G') cp) E' a Y ((p : ℝ) ^ G') hV ?_ ?_ hNsN1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro t ht
    exact flatDeg_bounds hm2 (by linarith) hW t (hTT ▸ ht)
  · intro jj
    obtain ⟨_, _, _, _, _, _, _, hlet, _⟩ := hV
    exact le_min (hlet jj) (le_trans (letters_card_le hF' hGn jj) (by omega))
  · rw [hTT]
    exact hNs2
  · omega
  · intro jj xx hxx
    have := Nat.pow_le_pow_right (by omega : p > 0) (dist_le hF' jj xx hxx)
    exact_mod_cast this
  · linarith
  · have hlog : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
    have hNsq2 : (Ns : ℝ) ^ 2 ≤ (N1 : ℝ) ^ 2 := by
      have := Nat.pow_le_pow_left hNsN1 2
      exact_mod_cast this
    have s1 : Ck * ((Ns : ℝ) ^ 2 * Real.log a) ≤ |Ck| * ((Ns : ℝ) ^ 2 * Real.log a) :=
      mul_le_mul_of_nonneg_right (le_abs_self _) (mul_nonneg (sq_nonneg _) hlog)
    have s2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNsq2 hlog) (abs_nonneg Ck)
    have s3 : 0 ≤ (C - |Ck|) * ((N1 : ℝ) ^ 2 * Real.log a) :=
      mul_nonneg (by linarith) (mul_nonneg (sq_nonneg _) hlog)
    linarith
  · have hNs2R : (Ns : ℝ) ≤ 2 * (TT.card : ℝ) := by exact_mod_cast hNs2
    have hq : (0 : ℝ) ≤ ((r + K : ℕ) : ℝ) ^ 2 * Y ^ 2 := by positivity
    have := mul_le_mul_of_nonneg_left hNs2R hq
    linarith
  · intro t ht
    exact hE t (hTT ▸ ht)
  · have hr1 : 1 ≤ r := by omega
    have sq_level_le_degree : N1 + 3 * r ≤ r + K := by omega
    have hQ1 : 1 ≤ p ^ G' := Nat.one_le_pow _ _ (by omega)
    have hpQ : p ≤ p ^ G' := Nat.le_self_pow (by omega) p
    have hcp1 : 1 ≤ cp := le_trans (by omega : 1 ≤ cStar) (Nat.le_add_right _ _)
    have hα : alphaMax p F (r + K) ≤ 1 + r * (r + K) * p ^ G' := alphaMax_le hF' hr1 p (by omega) (r + K)
    have hrk : 1 ≤ r * (r + K) := by
      have := Nat.mul_le_mul hr1 (by omega : 1 ≤ r + K)
      simpa using this
    have b1 : cp ≤ cp * (r * (r + K) * p ^ G') := by
      have := Nat.mul_le_mul_left cp (Nat.mul_le_mul hrk hQ1)
      simpa using this
    have b2 : cp * p ^ G' ≤ cp * (r * (r + K) * p ^ G') := by
      have := Nat.mul_le_mul_right (p ^ G') hrk
      exact Nat.mul_le_mul_left cp (by simpa using this)
    have b3 : (r + K) * p ^ G' ≤ cp * (r * (r + K) * p ^ G') := by
      calc (r + K) * p ^ G' = 1 * 1 * ((r + K) * p ^ G') := by ring
        _ ≤ cp * r * ((r + K) * p ^ G') := Nat.mul_le_mul_right _ (Nat.mul_le_mul hcp1 hr1)
        _ = cp * (r * (r + K) * p ^ G') := by ring
    have hcα : cp * alphaMax p F (r + K) ≤ cp + cp * (r * (r + K) * p ^ G') := by
      have := Nat.mul_le_mul_left cp hα
      rw [Nat.mul_add, Nat.mul_one] at this
      exact this
    have hinner : (2 * p ^ G' + 3) * cp + (r + K) * p ^ G' + cp * alphaMax p F (r + K) + 3 * cp ≤
        11 * (cp * (r * (r + K) * p ^ G')) := by linarith
    have hmS : mStar p F (r + K) N1 (p ^ G') cp ≤ (N1 + 1) * (11 * (cp * (r * (r + K) * p ^ G'))) := by
      show (N1 + 1) * ((2 * p ^ G' + 3) * cp + (r + K) * p ^ G' + cp * alphaMax p F (r + K) + 3 * cp) ≤ _
      exact Nat.mul_le_mul_left _ hinner
    have hNrk : N1 + r * (r + K) ≤ 2 * (r * (r + K)) := by
      have : r + K ≤ r * (r + K) := by
        have := Nat.mul_le_mul_right (r + K) hr1
        simpa using this
      linarith
    have hE0 : E0 p r (r + K) N1 G' cp ≤ 30 * (cp * (r * (r + K) * p ^ G')) * p ^ G' :=
      calc E0 p r (r + K) N1 G' cp = 15 * cp * (N1 + r * (r + K)) * (p ^ G') ^ 2 := rfl
        _ ≤ 15 * cp * (2 * (r * (r + K))) * (p ^ G') ^ 2 :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hNrk)
        _ = 30 * (cp * (r * (r + K) * p ^ G')) * p ^ G' := by ring
    have hB1 : 1 ≤ cp * (r * (r + K) * p ^ G') := le_trans hcp1 b1
    have hsum : E0 p r (r + K) N1 G' cp + mStar p F (r + K) N1 (p ^ G') cp + 1 ≤
        cp * (r * (r + K) * p ^ G') * (30 * p ^ G' + 11 * (N1 + 1) + 1) := by linarith
    have f1Q : Ns * p ^ G' ≤ 2 * TT.card * p ^ G' := Nat.mul_le_mul_right _ hNs2
    have f2 : Ns * N1 ≤ r * TT.card :=
      le_trans (Nat.mul_le_mul_right N1 hNsN1) (by rw [← sq]; exact hNsq)
    have g2 : r * TT.card ≤ r * TT.card * p ^ G' := by
      have := Nat.mul_le_mul_left (r * TT.card) hQ1
      simpa using this
    have g0 : TT.card ≤ r * TT.card := by
      have := Nat.mul_le_mul_right TT.card hr1
      simpa using this
    have g1 : TT.card * p ^ G' ≤ r * TT.card * p ^ G' := Nat.mul_le_mul_right _ g0
    have g3 : TT.card ≤ r * TT.card * p ^ G' := le_trans g0 g2
    have hX : Ns * (30 * p ^ G' + 11 * (N1 + 1) + 1) ≤ 95 * (r * TT.card * p ^ G') := by linarith
    have hnat : 32 * p * (r + K) ^ 2 * Ns * (p ^ G') ^ 2 *
        (E0 p r (r + K) N1 G' cp + mStar p F (r + K) N1 (p ^ G') cp + 1) ≤
        3040 * ((r + K) ^ 3 * r ^ 2 * TT.card * (p ^ G') ^ 5 * cp) := by
      calc 32 * p * (r + K) ^ 2 * Ns * (p ^ G') ^ 2 *
            (E0 p r (r + K) N1 G' cp + mStar p F (r + K) N1 (p ^ G') cp + 1)
          ≤ 32 * p ^ G' * (r + K) ^ 2 * Ns * (p ^ G') ^ 2 *
            (cp * (r * (r + K) * p ^ G') * (30 * p ^ G' + 11 * (N1 + 1) + 1)) := by gcongr
        _ = 32 * (r + K) ^ 3 * (p ^ G') ^ 4 * cp * r * (Ns * (30 * p ^ G' + 11 * (N1 + 1) + 1)) := by ring
        _ ≤ 32 * (r + K) ^ 3 * (p ^ G') ^ 4 * cp * r * (95 * (r * TT.card * p ^ G')) :=
          Nat.mul_le_mul_left _ hX
        _ = 3040 * ((r + K) ^ 3 * r ^ 2 * TT.card * (p ^ G') ^ 5 * cp) := by ring
    have hR : ((32 * p * (r + K) ^ 2 * Ns * (p ^ G') ^ 2 *
        (E0 p r (r + K) N1 G' cp + mStar p F (r + K) N1 (p ^ G') cp + 1) : ℕ) : ℝ) ≤
        ((3040 * ((r + K) ^ 3 * r ^ 2 * TT.card * (p ^ G') ^ 5 * cp) : ℕ) : ℝ) := by exact_mod_cast hnat
    have hcpR : (cp : ℝ) = (cStar : ℝ) + ((r : ℝ) * TT.card * c0 + 2 * r * n' * cpp) := by
      rw [hcpdef]
      unfold cPrime
      push_cast
      ring
    push_cast at hR
    rw [hcpR] at hR
    have hY0 : (0 : ℝ) ≤ Y := by linarith
    have hZ : (0 : ℝ) ≤ ((r + K : ℕ) : ℝ) ^ 3 * (r : ℝ) ^ 2 * (TT.card : ℝ) * ((p : ℝ) ^ G') ^ 5 *
        ((cStar : ℝ) + ((r : ℝ) * TT.card * c0 + 2 * r * n' * cpp)) := by positivity
    have h1 := mul_le_mul_of_nonneg_right hR hY0
    have h2 := mul_nonneg (mul_nonneg (by linarith [abs_nonneg Ck] : (0 : ℝ) ≤ C - 3040) hZ) hY0
    push_cast at ha h2 ⊢
    linarith
end Formalism.MainNotions.Pf14
