-- Prove2me | solution 1 for PI.CntNotPosW.gflag_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T12:50:41.147831+00:00
-- url     : https://prove2.me/submissions/22969c4f-6baf-46b7-84f1-57cdab45991a

import Mathlib
import Definitions.hex_17.hex_8f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_HermFormAnisotropicOrthSecond
import Definitions.hex_fb.hex_dc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountPositivity_LeadingMinorFullEqProd
import Theorems.hex_5c.hex_59.Thm_PI_CntNotPosW_lead_r
import Theorems.hex_40.hex_9e.Thm_PI_CntNotPosW_leadingMinor_full_eq_prod
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_fe.hex_ca.Thm_PI_CntNotPosW_card_le_of_negFamily
import Theorems.hex_a4.hex_ae.Thm_PI_CntNotPosW_h_v_v
import Theorems.hex_58.hex_d0.Thm_PI_CntNotPosW_h_v_zt
import Theorems.hex_ea.hex_09.Thm_PI_CntNotPosW_h_zero_swap
import Theorems.hex_fb.hex_c7.Thm_PI_CntNotPosW_h_zt_zt
import Theorems.hex_c7.hex_42.Thm_PI_CntNotPosW_hermForm_anisotropic_orth_second
import Theorems.hex_0e.hex_88.Thm_PI_CntNotPosW_hermForm_second_anisotropic
import Theorems.hex_c6.hex_13.Thm_PI_CntNotPosW_hermForm_vector_orth_second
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
open PI PI.CntNotPosW
open Matrix Formalism.BasicNotions Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {S : HSpace E} {r : ℕ} {T T' : ℕ}
namespace PI.CntNotPosW
theorem _root_.solution (F : FlagG S r (T : E)) (F' : FlagG S r (T' : E)) (τ : E →+* ℂ)
    (hτ : ∀ a, τ (star a) = starRingEnd ℂ (τ a)) {p' q' : ℕ}
    (hS : Formalism.UG.HasSignature (S.gram.map τ) p' q') (hq : q' = r + 1) (hG : Gflag F F' ≠ 0) :
    0 < (τ (Gflag F F')).re := by
  have hns : ∀ x : E, τ x * τ (star x) = ((Complex.normSq (τ x) : ℝ) : ℂ) := by
    intro x; rw [hτ, Complex.mul_conj]
  have hGf : Gflag F F' = leadMinorE (Zhat F F') (r + 1) * star (leadMinorE (Zhat F F') (r + 1)) -
      (T : E) * (T' : E) * (leadMinorE (Zhat F F') r * star (leadMinorE (Zhat F F') r)) := rfl
  set D1 := leadMinorE (Zhat F F') (r + 1) with hD1
  set D0 := leadMinorE (Zhat F F') r with hD0
  set R : ℝ := Complex.normSq (τ D1) - (T : ℝ) * T' * Complex.normSq (τ D0) with hR
  have hτG : τ (Gflag F F') = (R : ℂ) := by
    rw [hGf, map_sub, map_mul, map_mul, map_mul, map_mul, hns, hns, map_natCast, map_natCast, hR]
    push_cast
    ring
  rw [hτG, Complex.ofReal_re]
  by_contra hle
  push Not at hle
  have hne : R ≠ 0 := by
    intro h0
    apply hG
    apply τ.injective
    rw [hτG, h0, map_zero, Complex.ofReal_zero]
  have hlt : R < 0 := lt_of_le_of_ne hle hne
  by_cases hP : (Pm F F').det = 0
  · have : D0 = 0 := by rw [hD0, lead_r, hP]
    rw [hR, this, map_zero, Complex.normSq_zero, mul_zero, sub_zero] at hlt
    exact absurd hlt (not_lt.2 (Complex.normSq_nonneg _))
  · have hD1e : D1 = beta F F' * D0 := by rw [hD1, leadingMinor_full_eq_prod F F' hP, hD0, lead_r]
    have hD0ne : τ D0 ≠ 0 := by
      rw [hD0, lead_r, map_ne_zero]
      exact hP
    have hpos0 : 0 < Complex.normSq (τ D0) := Complex.normSq_pos.2 hD0ne
    set nb := Complex.normSq (τ (beta F F')) with hnb
    have hRe : R = Complex.normSq (τ D0) * (nb - (T : ℝ) * T') := by
      rw [hR, hD1e, map_mul, Complex.normSq_mul, hnb]
      ring
    have hbT : nb < (T : ℝ) * T' := by
      rw [hRe] at hlt
      by_contra h
      push Not at h
      have : 0 ≤ Complex.normSq (τ D0) * (nb - (T : ℝ) * T') :=
        mul_nonneg hpos0.le (by linarith)
      linarith
    have hnb0 : 0 ≤ nb := Complex.normSq_nonneg _
    have hTpos : (0 : ℝ) < T := by
      rcases Nat.eq_zero_or_pos T with h | h
      · rw [h] at hbT; simp at hbT; linarith
      · exact_mod_cast h
    have hTE : (T : E) ≠ 0 := by
      have : T ≠ 0 := by exact_mod_cast hTpos.ne'
      exact_mod_cast this
    let w : Fin r ⊕ Bool → S.V := Sum.elim (vv F F') (fun b => if b then zt2 F F' else zt F F')
    let d : Fin r ⊕ Bool → ℝ := Sum.elim (fun _ => -2) (fun b => if b then -(T' : ℝ) + nb / T else -(T : ℝ))
    have hoff : ∀ i j, i ≠ j → S.hT (w i) (w j) = 0 := by
      intro i j hij
      rcases i with a | bi <;> rcases j with b | bj
      · have hab : a ≠ b := fun h => hij (by rw [h])
        simp only [w, Sum.elim_inl, h_v_v F F' hP, if_neg hab]
      · cases bj
        · simp only [w, Sum.elim_inl, Sum.elim_inr]; exact h_v_zt F F' hP a
        · simp only [w, Sum.elim_inl, Sum.elim_inr]; exact hermForm_vector_orth_second F F' hP a
      · cases bi
        · simp only [w, Sum.elim_inl, Sum.elim_inr]; exact h_zero_swap S (h_v_zt F F' hP b)
        · simp only [w, Sum.elim_inl, Sum.elim_inr]; exact h_zero_swap S (hermForm_vector_orth_second F F' hP b)
      · cases bi <;> cases bj
        · exact absurd rfl hij
        · simp only [w, Sum.elim_inr]; exact hermForm_anisotropic_orth_second F F' hTE
        · simp only [w, Sum.elim_inr]; exact h_zero_swap S (hermForm_anisotropic_orth_second F F' hTE)
        · exact absurd rfl hij
    have hdiag : ∀ i, τ (S.hT (w i) (w i)) = (d i : ℂ) := by
      intro i
      rcases i with a | b
      · simp only [w, d, Sum.elim_inl, h_v_v F F' hP, ↓reduceIte, map_neg]
        rw [show (2 : E) = ((2 : ℕ) : E) by norm_num, map_natCast]
        norm_num
      · cases b
        · simp only [w, d, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte]
          rw [h_zt_zt]
          simp
        · simp only [w, d, Sum.elim_inr, ↓reduceIte]
          rw [hermForm_second_anisotropic F F' hTE, map_add, map_div₀, map_mul, hns, map_neg, map_natCast, map_natCast, hnb]
          push_cast
          ring
    have hneg : ∀ i, d i < 0 := by
      intro i
      rcases i with a | b
      · simp [d]
      · cases b
        · simp only [d, Sum.elim_inr, Bool.false_eq_true, ↓reduceIte]; linarith
        · simp only [d, Sum.elim_inr, ↓reduceIte]
          have : nb / T < T' := by
            rw [div_lt_iff₀ hTpos]; linarith
          linarith
    have hc := card_le_of_negFamily S τ hτ hS w d hoff hdiag hneg
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_bool] at hc
    omega
end PI.CntNotPosW
