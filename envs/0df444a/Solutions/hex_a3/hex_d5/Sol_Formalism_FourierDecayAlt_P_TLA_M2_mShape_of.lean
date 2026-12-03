-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.M2.mShape_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T08:24:11.73767+00:00
-- url     : https://prove2.me/submissions/4e24a44d-62dd-4ecc-b88f-a6773c9cc9da

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_6c.hex_9b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_RuleGD
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_4a.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_StarStartConjugationIdentity
import Theorems.hex_70.hex_d8.Thm_Formalism_FourierDecayAlt_P_TLA_M2_cz_zfns
import Theorems.hex_ca.hex_1c.Thm_Formalism_FourierDecayAlt_P_TLA_M2_cz_mul
import Theorems.hex_12.hex_5f.Thm_Formalism_FourierDecayAlt_P_TLA_M2_cz_smul
import Theorems.hex_e7.hex_e6.Thm_Formalism_FourierDecayAlt_P_TLA_M2_kMat_one
import Theorems.hex_b2.hex_63.Thm_Formalism_FourierDecayAlt_P_TLA_M2_kMat_smul
import Theorems.hex_f8.hex_c6.Thm_Formalism_FourierDecayAlt_P_TLA_M2_io_mul
import Theorems.hex_c4.hex_cf.Thm_Formalism_FourierDecayAlt_P_TLA_M2_io_sub
import Theorems.hex_0d.hex_18.Thm_Formalism_FourierDecayAlt_P_TLA_M2_io_star
import Theorems.hex_fe.hex_99.Thm_Formalism_FourierDecayAlt_P_TLA_M2_io_comm_kMat
import Theorems.hex_92.hex_9e.Thm_Formalism_FourierDecayAlt_P_TLA_M2_io_comm_io
import Theorems.hex_aa.hex_aa.Thm_Formalism_FourierDecayAlt_P_TLA_M2_fc_fns
import Theorems.hex_6e.hex_f3.Thm_Formalism_FourierDecayAlt_P_TLA_M2_fp_fns
import Theorems.hex_a7.hex_9a.Thm_Formalism_FourierDecayAlt_P_TLA_M2_fc_mul
import Theorems.hex_89.hex_dd.Thm_Formalism_FourierDecayAlt_P_TLA_M2_fc_smul
import Theorems.hex_9e.hex_e6.Thm_Formalism_FourierDecayAlt_P_TLA_M2_fp_smul
import Theorems.hex_24.hex_4d.Thm_Formalism_FourierDecayAlt_P_TLA_M2_fc3
import Theorems.hex_84.hex_8a.Thm_Formalism_FourierDecayAlt_P_TLA_M2_fp3
import Theorems.hex_2f.hex_63.Thm_Formalism_FourierDecayAlt_P_TLA_M2_wti_wt
import Theorems.hex_d2.hex_c1.Thm_Formalism_FourierDecayAlt_P_TLA_M2_phi_tau
import Theorems.hex_34.hex_ba.Thm_Formalism_FourierDecayAlt_P_TLA_M2_g1
import Theorems.hex_45.hex_38.Thm_Formalism_FourierDecayAlt_P_TLA_M2_g3
import Theorems.hex_d4.hex_c3.Thm_Formalism_FourierDecayAlt_P_TLA_M2_cz_phi
import Theorems.hex_9f.hex_f0.Thm_Formalism_FourierDecayAlt_P_TLA_M2_cz_tau
import Theorems.hex_83.hex_a5.Thm_Formalism_FourierDecayAlt_P_TLA_M2_star_dSpan
import Theorems.hex_25.hex_b0.Thm_Formalism_FourierDecayAlt_P_TLA_M2_conj_dSpan
import Theorems.hex_14.hex_84.Thm_Formalism_FourierDecayAlt_P_TLA_M2_cconj_dSpan
import Theorems.hex_4f.hex_1b.Thm_Formalism_FourierDecayAlt_P_TLA_M2_pow_conj_mem
import Theorems.hex_f5.hex_d3.Thm_Formalism_FourierDecayAlt_P_TLA_M2_pow_conj
import Theorems.hex_f9.hex_c5.Thm_Formalism_FourierDecayAlt_P_TLA_M2_star_start_conjugation_identity
import Theorems.hex_8f.hex_6d.Thm_Formalism_FourierDecayAlt_P_TLA_M2_frame_l
import Theorems.hex_ef.hex_28.Thm_Formalism_FourierDecayAlt_P_TLA_M2_frame_m
import Theorems.hex_44.hex_86.Thm_Formalism_FourierDecayAlt_P_TLA_M2_cz3
import Theorems.hex_d4.hex_bd.Thm_Formalism_FourierDecayAlt_P_Fr10_io_mul
import Theorems.hex_72.hex_e3.Thm_Formalism_FourierDecayAlt_P_Fr5_io_mul
import Theorems.hex_8c.hex_a0.Thm_Formalism_FourierDecayAlt_P_Fr5_io_star
import Theorems.hex_8f.hex_ae.Thm_Formalism_FourierDecayAlt_P_Fr6_io_mul
import Theorems.hex_d4.hex_ea.Thm_Formalism_FourierDecayAlt_P_Fr6_io_sub
import Theorems.hex_01.hex_c5.Thm_Formalism_FourierDecayAlt_P_Fr7_io_mul
import Theorems.hex_d6.hex_3d.Thm_Formalism_FourierDecayAlt_P_Fr8_io_mul
import Theorems.hex_82.hex_fa.Thm_Formalism_FourierDecayAlt_P_Fr8_io_star
import Theorems.hex_bd.hex_01.Thm_Formalism_FourierDecayAlt_P_Fr8_wti_wt
import Theorems.hex_e2.hex_2c.Thm_Formalism_FourierDecayAlt_P_Fr9_io_sub
import Theorems.hex_96.hex_df.Thm_Formalism_FourierDecayAlt_P_Fr9_wti_wt
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_26.hex_1c.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_GG
import Theorems.hex_6f.hex_88.Thm_Formalism_FourierDecayAlt_P_RuleGD_m_GGi
import Theorems.hex_24.hex_c8.Thm_Formalism_FourierDecayAlt_P_Wd11_io_mul
import Theorems.hex_f1.hex_19.Thm_Formalism_FourierDecayAlt_P_Wd11_io_star
import Theorems.hex_07.hex_2d.Thm_Formalism_FourierDecayAlt_P_frame_of_admissible_word
import Theorems.hex_af.hex_6b.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m___020c678e767a
import Theorems.hex_98.hex_ca.Thm_P2M_Formalism_FourierDecayAlt_P_RuleGD_m__b_202003117e66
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
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.M2
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL Formalism.FourierDecayAlt.P.RuleGD
namespace Formalism.FourierDecayAlt.P.TLA.M2
theorem _root_.solution (hLS : LShape) : MShape := by
  intro A S _ _ _ _ _ _ r L st w hL h hA Y hY hr hY1
  obtain ⟨hc, hci, hl⟩ := hLS A S r L st w hL h hA
  have hδ := hl (Y - 1) hY1 (by rw [sub_add_cancel]; exact hY)
  have hfr := Formalism.FourierDecayAlt.P.frame_of_admissible_word A S r L st w hL h hA
  have hcic : (ofWord L st w).ci * (ofWord L st w).c = 1 := hfr.c_ci.2
  have hX0 : star ((st.frame : FrameData S A).l L (Y - 1)) =
      io (star (L.l0 (Y - 1) + L.ζb * L.ζi * L.GGi * st.ee (Y - 1))) := by
    rw [frame_l, io_star]
  have hS := star_dSpan hL h hδ
  rw [hX0] at hS
  have hm0 : (st.frame : FrameData S A).m L Y = io (star (L.l0 (Y - 1) + L.ζb * L.ζi * L.GGi * st.ee (Y - 1))) := by
    rw [frame_m, hX0]
  have hm : (ofWord L st w).m L Y = (ofWord L st w).ci * (wti L ^ (ofWord L st w).N *
        io (star (L.l0 (Y - 1) + L.ζb * L.ζi * L.GGi * st.ee (Y - 1))) * wt L ^ (ofWord L st w).N) *
        (ofWord L st w).c +
      (ofWord L st w).ci * (wti L ^ (ofWord L st w).N *
        star ((ofWord L st w).l L (Y - 1) - (st.frame : FrameData S A).l L (Y - 1)) * wt L ^ (ofWord L st w).N) *
        (ofWord L st w).c := by
    rw [← hX0]
    simp only [FrameData.m, FrameData.di, FrameData.d]
    rw [star_sub]
    noncomm_ring
  have hXc : (wti L : SlopeTestRemainingChoices S A) * io (star (L.l0 (Y - 1) + L.ζb * L.ζi * L.GGi * st.ee (Y - 1))) * wt L =
      io (star (L.l0 (Y - 1) + L.ζb * L.ζi * L.GGi * st.ee (Y - 1))) - io (L.TT • (L.ζbi * L.GGi)) := by
    unfold wti wt
    rw [← io_mul, ← io_mul, star_start_conjugation_identity L st hL h, io_sub]
  have hWW : wti L * wt L = (1 : SlopeTestRemainingChoices S A) := by
    unfold wti wt
    rw [← io_mul, wti_wt]
    exact map_one (Matrix.scalar (Ix S))
  have hk : ∀ M : SlopeTestRemainingChoices S A, kMat st M → Commute (wt L) M ∧ Commute (wti L) M ∧
      Commute (io (L.TT • (L.ζbi * L.GGi))) M := fun M hM =>
    ⟨io_comm_kMat hM (cz3 h (by simp [zfns]) (by simp [zfns]) (by simp [zfns])),
      io_comm_kMat hM (cz3 h (by simp [zfns]) (by simp [zfns]) (by simp [zfns])),
      io_comm_kMat hM (cz_smul _ (cz_mul (cz_zfns h (by simp [zfns])) (cz_zfns h (by simp [zfns]))))⟩
  have hφ : Commute (wti L : SlopeTestRemainingChoices S A) (io (L.ζ * L.ζbi * L.GGi)) :=
    io_comm_io (fp3 L (m_ζ L) (m_ζbi L) (m_GGi L) _ (fc3 L (m_GG L) (m_ζi L) (m_ζbi L)))
  have hτ : Commute (wti L : SlopeTestRemainingChoices S A) (io (L.TT • L.ζi)) :=
    io_comm_io (fp_smul _ (fp_fns L (m_ζi L)) _ (fc3 L (m_GG L) (m_ζi L) (m_ζbi L)))
  have hs : Commute (io (L.TT • (L.ζbi * L.GGi)) : SlopeTestRemainingChoices S A) (wt L) :=
    io_comm_io (fp3 L (m_ζ L) (m_ζb L) (m_GGi L) _ (fc_smul _ (fc_mul (fc_fns L (m_ζbi L)) (fc_fns L (m_GGi L)))))
  have hφc : Commute (ofWord L st w).ci (io (L.ζ * L.ζbi * L.GGi)) := (io_comm_kMat hci (cz_phi h)).symm
  have hτc : Commute (ofWord L st w).ci (io (L.TT • L.ζi)) := (io_comm_kMat hci (cz_tau h)).symm
  have hcs : (ofWord L st w).ci * io (L.TT • (L.ζbi * L.GGi)) * (ofWord L st w).c = io (L.TT • (L.ζbi * L.GGi)) := by
    rw [mul_assoc, (hk _ hc).2.2.eq, ← mul_assoc, hcic, one_mul]
  have hφτ : (io (L.ζ * L.ζbi * L.GGi) : SlopeTestRemainingChoices S A) * io (L.TT • L.ζi) = io (L.TT • (L.ζbi * L.GGi)) := by
    rw [← io_mul, phi_tau]
  rw [hm0, hm]
  generalize (io (star (L.l0 (Y - 1) + L.ζb * L.ζi * L.GGi * st.ee (Y - 1))) : SlopeTestRemainingChoices S A) = X at hS hXc ⊢
  generalize star ((ofWord L st w : FrameData S A).l L (Y - 1) - (st.frame : FrameData S A).l L (Y - 1)) = D at hS ⊢
  generalize (ofWord L st w : FrameData S A).N = N
  have T1 : (ofWord L st w).ci * (wti L ^ N * X * wt L ^ N) * (ofWord L st w).c - X ∈
      dSpan st X (io (L.ζ * L.ζbi * L.GGi)) (io (L.TT • L.ζi)) := by
    rw [pow_conj hWW hs hXc N]
    have e : (ofWord L st w).ci * (X - (N : ℂ) • io (L.TT • (L.ζbi * L.GGi))) * (ofWord L st w).c - X =
        (ofWord L st w).ci * (X * (ofWord L st w).c - (ofWord L st w).c * X) * 1 +
          io (L.ζ * L.ζbi * L.GGi) * io (L.TT • L.ζi) * ((-(N : ℂ)) • 1) := by
      calc (ofWord L st w).ci * (X - (N : ℂ) • io (L.TT • (L.ζbi * L.GGi))) * (ofWord L st w).c - X =
          (ofWord L st w).ci * X * (ofWord L st w).c -
            (N : ℂ) • ((ofWord L st w).ci * io (L.TT • (L.ζbi * L.GGi)) * (ofWord L st w).c) - X := by
            rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc]
        _ = (ofWord L st w).ci * X * (ofWord L st w).c - (ofWord L st w).ci * (ofWord L st w).c * X +
            (-(N : ℂ)) • io (L.TT • (L.ζbi * L.GGi)) := by
            rw [hcs, hcic, one_mul, neg_smul]; abel
        _ = _ := by
            rw [hφτ, mul_smul_comm, mul_one, mul_one, mul_sub, ← mul_assoc, ← mul_assoc]
    rw [e]
    exact add_mem (g1 hci hc (kMat_one st)) (g3 (kMat_smul _ (kMat_one st)))
  have T2 : (ofWord L st w).ci * (wti L ^ N * D * wt L ^ N) * (ofWord L st w).c ∈
      dSpan st X (io (L.ζ * L.ζbi * L.GGi)) (io (L.TT • L.ζi)) :=
    cconj_dSpan hc hci hφc hτc (pow_conj_mem (fun M hM => conj_dSpan hWW hk hφ hτ hXc hM) N hS)
  rw [add_sub_right_comm]
  exact add_mem T1 T2
end Formalism.FourierDecayAlt.P.TLA.M2
