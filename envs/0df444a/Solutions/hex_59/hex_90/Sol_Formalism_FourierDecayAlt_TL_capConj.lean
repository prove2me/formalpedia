-- Prove2me | solution 1 for Formalism.FourierDecayAlt.TL.capConj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T10:13:46.111238+00:00
-- url     : https://prove2.me/submissions/1dd3fc4e-3b30-46c5-a292-863166ad9622

import Definitions.hex_52.hex_b7.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FnComm
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_d4.hex_de.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CommuteAvrBvrOfCommuteSiteOps
import Theorems.hex_4a.hex_bf.Thm_Formalism_FourierDecayAlt_TL_Eff_smul
import Theorems.hex_f7.hex_a2.Thm_Formalism_FourierDecayAlt_TL_eff_Dr
import Theorems.hex_c7.hex_7b.Thm_Formalism_FourierDecayAlt_TL_eff_Drb
import Theorems.hex_1b.hex_bf.Thm_Formalism_FourierDecayAlt_TL_eff_Z
import Theorems.hex_ea.hex_86.Thm_Formalism_FourierDecayAlt_TL_eff_Zb
import Theorems.hex_df.hex_6c.Thm_Formalism_FourierDecayAlt_TL_qq_Dr
import Theorems.hex_03.hex_d2.Thm_Formalism_FourierDecayAlt_TL_cj_add
import Theorems.hex_a0.hex_0d.Thm_Formalism_FourierDecayAlt_TL_commute_Avr_Bvr_of_commute_siteOps
import Theorems.hex_f1.hex_0e.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPoly_smul
import Theorems.hex_7d.hex_06.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_smul
import Theorems.hex_52.hex_04.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_smul
import Theorems.hex_00.hex_02.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_succ
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_da.hex_db.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_smul
import Theorems.hex_46.hex_3e.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_succ
import Theorems.hex_55.hex_70.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_add
import Theorems.hex_46.hex_75.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_smul
import Theorems.hex_ab.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_zero
import Theorems.hex_e7.hex_c4.Thm_Formalism_FourierDecayAlt_P_Qx8_Rep_zero
import Theorems.hex_7b.hex_a8.Thm_Formalism_FourierDecayAlt_P_RuleGD_cj_apply
import Theorems.hex_ac.hex_9a.Thm_Formalism_FourierDecayAlt_P_RuleGD_cj_fix
import Theorems.hex_8a.hex_9f.Thm_Formalism_FourierDecayAlt_P_RuleGD_fc
import Theorems.hex_d5.hex_4e.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_c
import Theorems.hex_77.hex_e7.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_cb
import Theorems.hex_b2.hex_07.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_cbi
import Theorems.hex_cc.hex_ac.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_ci
import Theorems.hex_07.hex_08.Thm_Formalism_FourierDecayAlt_TL_zetaQQ
import Theorems.hex_a4.hex_0a.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m__bi_812628c5ee53
import Theorems.hex_bd.hex_db.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m__i_0b1ea39e3534


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.TL
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.P.RuleGD
namespace Formalism.FourierDecayAlt.TL
theorem _root_.solution : CapConj := by
  intro A _ _ _ _ r L st h Y hY hi hn s
  obtain ⟨⟨a10, b10, a01, b01, a11, b11⟩, h00⟩ := zetaQQ A r L st h.starLev h.start Y hY hi
  obtain ⟨c00, d00⟩ := h00 hn
  have e1 := eff_Dr L
  have e2 := eff_Drb L
  have e3 := eff_Z L
  have e4 := eff_Zb L
  constructor
  · have hχ : ∀ x, cZb L (cDrb L x) = L.Dbi * x * L.Db := fun x => by
      simp only [cZb, cDrb, cj_apply, LevelData.Dbi, LevelData.Db, mul_assoc]
    have q00 : cZb L (st.QQ Y 0 0) = st.QQ Y 0 0 + L.ζbi * st.QQ Y 1 0 := cj_add _ _ _ _ c00
    have q01 : cZb L (st.QQ Y 0 1) = st.QQ Y 0 1 + L.ζbi * st.QQ Y 1 1 := cj_add _ _ _ _ a01
    have q10 : cZb L (st.QQ Y 1 0) = st.QQ Y 1 0 := cj_fix _ _ _ _ b10.eq
    have q11 : cZb L (st.QQ Y 1 1) = st.QQ Y 1 1 := cj_fix _ _ _ _ b11.eq
    have n1 : cZb L (cDrb L (nP L st Y 1)) = nP L st Y 1 := by
      simp only [nP, map_add, map_mul, (qq_Dr h Y _ _).2, (e2.P Y).1, (e2.P Y).2, (e4.P Y).1, (e4.P Y).2, add_zero, q10, q11]
    have n0 : cZb L (cDrb L (nP L st Y 0)) = nP L st Y 0 + bP L st Y := by
      simp only [bP, nP, map_add, map_mul, (qq_Dr h Y _ _).2, (e2.P Y).1, (e2.P Y).2, (e4.P Y).1, (e4.P Y).2, add_zero,
        q00, q01]
      noncomm_ring
    have nb : cZb L (cDrb L (bP L st Y)) = bP L st Y := by
      rw [bP, map_mul, map_mul, n1, e2.f _ (m_ζbi L), e4.f _ (m_ζbi L)]
    induction s with
    | zero => simp [cst]
    | succ s ih =>
      have : L.Dbi ^ (s + 1) * cst L st Y * L.Db ^ (s + 1) = L.Dbi * (L.Dbi ^ s * cst L st Y * L.Db ^ s) * L.Db := by
        rw [pow_succ', pow_succ]; simp only [mul_assoc]
      rw [this, ih, ← hχ]
      simp only [map_add, map_mul, e2.smul, e4.smul, n0, n1, nb, (e2.M _).1, (e2.M _).2, (e4.M _).1, (e4.M _).2, sub_zero]
      push_cast
      rw [sub_sub, add_smul, one_smul]
      noncomm_ring
  · have hψ : ∀ x, cZ L (cDr L x) = L.Di * x * L.D := fun x => by
      simp only [cZ, cDr, cj_apply, LevelData.Di, LevelData.D, mul_assoc]
    have q00 : cZ L (st.QQ Y 0 0) = st.QQ Y 0 0 + L.ζi * -st.QQ Y 0 1 := cj_add _ _ _ _ (by rw [d00, sub_eq_add_neg])
    have q10 : cZ L (st.QQ Y 1 0) = st.QQ Y 1 0 + L.ζi * -st.QQ Y 1 1 := cj_add _ _ _ _ (by rw [a10, sub_eq_add_neg])
    have q01 : cZ L (st.QQ Y 0 1) = st.QQ Y 0 1 := cj_fix _ _ _ _ b01.eq
    have q11 : cZ L (st.QQ Y 1 1) = st.QQ Y 1 1 := cj_fix _ _ _ _ a11.eq
    have zi : ∀ y ∈ siteOps L, Commute L.ζi y := by
      intro y hy
      simp only [siteOps, Set.mem_union, Set.mem_range] at hy
      rcases hy with ((((⟨l, rfl⟩ | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩
      exacts [(L.p_ζi l).symm, (L.pb_ζi l).symm, fc L (m_ζi L) (m_c L l), fc L (m_ζi L) (m_ci L l),
        fc L (m_ζi L) (m_cb L l), fc L (m_ζi L) (m_cbi L l)]
    have bM' : bM L st Y = L.Avr Y * (L.ζi * st.QQ Y 0 1) + L.Bvr Y * (L.ζi * st.QQ Y 1 1) := by
      rw [bM, mul_add, (commute_Avr_Bvr_of_commute_siteOps (h.qq_site Y 0 1) Y).1.eq, (commute_Avr_Bvr_of_commute_siteOps (h.qq_site Y 1 1) Y).2.eq, ← mul_assoc, ← mul_assoc,
        (commute_Avr_Bvr_of_commute_siteOps zi Y).1.eq, (commute_Avr_Bvr_of_commute_siteOps zi Y).2.eq, mul_assoc, mul_assoc]
    have nb : cZ L (cDr L (bM L st Y)) = bM L st Y := by
      simp only [bM, map_add, map_mul, (qq_Dr h Y _ _).1, (e1.M _).1, (e1.M _).2, (e3.M _).1, (e3.M _).2, sub_zero, q01, q11,
        e1.f _ (m_ζi L), e3.f _ (m_ζi L)]
    induction s with
    | zero => simp only [cst, nP, pow_zero, Nat.cast_zero, zero_smul, add_zero, sub_zero, one_mul, mul_one]; noncomm_ring
    | succ s ih =>
      have : L.Di ^ (s + 1) * cst L st Y * L.D ^ (s + 1) = L.Di * (L.Di ^ s * cst L st Y * L.D ^ s) * L.D := by
        rw [pow_succ', pow_succ]; simp only [mul_assoc]
      rw [this, ih, ← hψ]
      simp only [map_add, map_sub, map_mul, e1.smul, e3.smul, nb, (qq_Dr h Y _ _).1, (e1.M _).1, (e1.M _).2, (e3.M _).1,
        (e3.M _).2, (e1.P _).1, (e1.P _).2, (e3.P _).1, (e3.P _).2, sub_zero, add_zero, q00, q01, q10, q11]
      push_cast
      rw [add_assoc Y, add_smul, one_smul]
      generalize (s : ℂ) • bM L st Y = u
      rw [bM']
      noncomm_ring
end Formalism.FourierDecayAlt.TL
