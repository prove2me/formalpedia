-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.NFx3.modelSHyp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T16:51:41.228148+00:00
-- url     : https://prove2.me/submissions/5e0e6a19-e64c-4ce4-81d9-db62b9f97477

import Definitions.hex_d1.hex_a7.Def_Formalism_HermitianCurvature_StatementNF
import Definitions.hex_8b.hex_a5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LowerLevelsSameScalar
import Definitions.hex_f2.hex_e5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_LevelCoordinatesCommute
import Definitions.hex_d6.hex_b1.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_InterpolationInverseMatrixSumIdentity
import Theorems.hex_1f.hex_90.Thm_Formalism_FourierDecayAlt_P_NFx3_poly_pad
import Theorems.hex_a9.hex_50.Thm_Formalism_FourierDecayAlt_P_Fr5_w1
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_e4.hex_9f.Thm_Formalism_FourierDecayAlt_P_Mx5_star_kap
import Theorems.hex_c5.hex_a3.Thm_Formalism_FourierDecayAlt_P_Mx6_star_kap
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_28.hex_6a.Thm_Formalism_FourierDecayAlt_P_Mx7_kap_comm_sc
import Theorems.hex_de.hex_7e.Thm_Formalism_FourierDecayAlt_P_Mx7_star_kap
import Theorems.hex_9b.hex_09.Thm_Formalism_FourierDecayAlt_P_Mx8_QQr_ent
import Theorems.hex_af.hex_b5.Thm_Formalism_FourierDecayAlt_P_Mx8_commutes_of_ent
import Theorems.hex_4a.hex_c9.Thm_Formalism_FourierDecayAlt_P_Mx8_kap_comm_sc
import Theorems.hex_35.hex_8b.Thm_Formalism_FourierDecayAlt_P_Mx8_qC_real
import Theorems.hex_80.hex_61.Thm_Formalism_FourierDecayAlt_P_Mx8_star_kap
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_5e.hex_d7.Thm_Formalism_FourierDecayAlt_P_lower_left_commute_model
import Theorems.hex_f7.hex_84.Thm_Formalism_FourierDecayAlt_P_star_generators
import Theorems.hex_ee.hex_b3.Thm_Formalism_FourierDecayAlt_P_transfer_determinant
import Theorems.hex_4a.hex_61.Thm_Formalism_FourierDecayAlt_P_transfer_hermitian
import Theorems.hex_c1.hex_18.Thm_Formalism_FourierDecayAlt_P_transfer_leading
import Theorems.hex_66.hex_c9.Thm_Formalism_FourierDecayAlt_P_transfer_rtt
import Theorems.hex_80.hex_23.Thm_Formalism_FourierDecayAlt_P_transfer_zeta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.NFx3
open Formalism.FourierDecayAlt.NF Formalism.FourierDecayAlt.M Formalism.FourierDecayAlt.P
namespace Formalism.FourierDecayAlt.P.NFx3
theorem _root_.solution : ModelSHyp := by
  intro P L hP hL
  obtain ⟨hp, hpb, hc, hci, hcb, hcbi, hz, hzi, hzb, hzbi, hG, hGi, -, -, hT⟩ := hL
  obtain ⟨hs, hsz, -, hsG, -, -⟩ := star_generators P
  have hH := transfer_hermitian P hP
  have hE : ∀ Y a b, star (QQr P Y a b) = QQr P (star Y) b a := fun Y a b => by
    rw [← hH Y]; rfl
  have hszb : star (zbA P) = zA P := by rw [← hsz, star_star]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · show star L.ζ = L.ζb
    rw [hz, hzb, hsz]
  · show star L.TT = L.TT
    rw [hT]; simp
  · intro l
    show star (L.c l) = L.cb l ∧ star (L.ci l) = L.cbi l ∧ star (L.p l) = -L.pb l
    rw [hc, hcb, hci, hcbi, hp, hpb]; exact hs l
  · exact ⟨fun Y hY => by rw [hH Y, hY], transfer_rtt P hP, transfer_determinant P hP, Mx8.qC_real P⟩
  · intro Y Y'; exact lower_left_commute_model P hP Y Y'
  · intro Y
    show t22 P Y = L.GG * NF.xA (kap P) Y
    rw [hG]; rfl
  · exact fun f => Mx7.star_kap P f
  · intro f g hg
    have : ∃ w, g = sc P w := by
      simp only [PreLevel.ops, PreLevel.fns, PreLevel.ofLevel, hp, hpb, hc, hci, hcb, hcbi, hz, hzi, hzb, hzbi, hG, hGi,
        Set.mem_union, Set.mem_range, Set.mem_insert_iff, Set.mem_singleton_iff] at hg
      rcases hg with (((((⟨l, rfl⟩ | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | (rfl | rfl | rfl | rfl | rfl | rfl)) | ⟨l, rfl⟩) | ⟨l, rfl⟩ <;>
        exact ⟨_, rfl⟩
    obtain ⟨w, rfl⟩ := this
    exact Mx7.kap_comm_sc P f w
  · obtain ⟨a11, a12, a21, a22, h⟩ := transfer_leading P hP
    refine ⟨P.k + 2, fun a b j => !![if j < P.k + 1 then a11 j else if j = P.k + 1 then 1 else 0,
      if j < P.k then a12 j else if j = P.k then -zA P else 0;
      if j < P.k then a21 j else if j = P.k then -zbA P else 0,
      if j < P.k - 1 then a22 j else if j = P.k - 1 then ggA P else 0] a b, ?_, ?_⟩
    · intro Y a b
      obtain ⟨h1, h2, h3, h4⟩ := h Y
      fin_cases a <;> fin_cases b
      · exact h1.trans (poly_pad (P.k + 1) (P.k + 2) (by omega) _ a11 Y).symm
      · refine h2.trans ?_
        rw [← smul_neg]; exact (poly_pad P.k (P.k + 2) (by omega) _ a12 Y).symm
      · refine h3.trans ?_
        rw [← smul_neg]; exact (poly_pad P.k (P.k + 2) (by omega) _ a21 Y).symm
      · exact h4.trans (poly_pad (P.k - 1) (P.k + 2) (by omega) _ a22 Y).symm
    · intro Y
      show t21 P Y = -(Y ^ P.k • L.ζb) + _
      rw [(h Y).2.2.1, hzb]
      congr 1
      refine Finset.sum_congr rfl fun j hj => ?_
      show _ = Y ^ j • (if j < P.k then a21 j else _)
      rw [if_pos (Finset.mem_range.1 hj)]
  · intro Y
    obtain ⟨z1, -, z3, z4⟩ := transfer_zeta P Y
    obtain ⟨w1, -, w3, w4⟩ := transfer_zeta P (star Y)
    have e21 : star (t21 P (star Y)) = t12 P Y := by have := hE (star Y) 1 0; rwa [star_star] at this
    have e12 : star (t12 P (star Y)) = t21 P Y := by have := hE (star Y) 0 1; rwa [star_star] at this
    have e22 : star (t22 P (star Y)) = t22 P Y := by have := hE (star Y) 1 1; rwa [star_star] at this
    have s1 := congrArg star w1
    have s3 := congrArg star w3.eq
    have s4 := congrArg star w4.eq
    simp only [star_sub, star_mul, star_neg, e21, e12, e22, hsz] at s1 s3 s4
    show t21 P Y * L.ζ = L.ζ * t21 P Y - t22 P Y ∧ t22 P Y * L.ζ = L.ζ * t22 P Y ∧ t12 P Y * L.ζ = L.ζ * t12 P Y ∧
      t12 P Y * L.ζb = L.ζb * t12 P Y + t22 P Y ∧ t21 P Y * L.ζb = L.ζb * t21 P Y ∧ t22 P Y * L.ζb = L.ζb * t22 P Y
    rw [hz, hzb]
    refine ⟨?_, z4.eq, z3.eq, ?_, s3.symm, s4.symm⟩
    · rw [sub_eq_iff_eq_add] at z1; rw [z1]; abel
    · rw [sub_eq_iff_eq_add] at s1; rw [s1]; abel
  · intro Y a b g hg
    have key : ∀ l, ∀ x ∈ Wd.ops (siteA P l), Commute (QQr P Y a b) x := fun l =>
      Mx8.commutes_of_ent P l _ (Mx8.QQr_ent P l) Y a b
    simp only [PreLevel.crdOps, PreLevel.ofLevel, hp, hpb, hc, hci, hcb, hcbi, Set.mem_union, Set.mem_range] at hg
    rcases hg with ((((⟨l, rfl⟩ | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩) | ⟨l, rfl⟩
    · exact key l _ (Or.inl (by simp [Wd.hol, siteA]))
    · exact key l _ (Or.inl (by simp [Wd.hol, siteA]))
    · exact key l _ (Or.inr (by rw [← (hs l).1, star_star]; simp [Wd.hol, siteA]))
    · exact key l _ (Or.inr (by rw [← (hs l).2.1, star_star]; simp [Wd.hol, siteA]))
    · exact key l _ (Or.inl (by simp [Wd.hol, siteA]))
    · have h := key l (-pbA P l) (Or.inr (by rw [← (hs l).2.2, star_star]; simp [Wd.hol, siteA]))
      simpa using h.neg_right
end Formalism.FourierDecayAlt.P.NFx3
