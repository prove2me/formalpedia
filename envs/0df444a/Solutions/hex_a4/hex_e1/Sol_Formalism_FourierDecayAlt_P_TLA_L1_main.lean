-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.TLA.L1.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T10:14:44.76553+00:00
-- url     : https://prove2.me/submissions/2a9f9025-a1ec-4486-a7a9-09e1aa797228

import Definitions.hex_44.hex_bc.Def_Formalism_HermitianCurvature_StatementTL
import Definitions.hex_5f.hex_07.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FrameOfAdmissibleWord
import Definitions.hex_82.hex_cd.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_L0ConstantPartCommute
import Definitions.hex_43.hex_70.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_FreeOf2RmatrixTranspose
import Definitions.hex_16.hex_8f.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_MinusId
import Theorems.hex_f0.hex_85.Thm_Formalism_FourierDecayAlt_P_TLA_L1_kMat_mul
import Theorems.hex_37.hex_24.Thm_Formalism_FourierDecayAlt_P_TLA_L1_kMat_sub
import Theorems.hex_61.hex_4c.Thm_Formalism_FourierDecayAlt_P_TLA_L1_kMat_neg
import Theorems.hex_ed.hex_df.Thm_Formalism_FourierDecayAlt_P_TLA_L1_kMat_smul
import Theorems.hex_fb.hex_72.Thm_Formalism_FourierDecayAlt_P_TLA_L1_kMat_one
import Theorems.hex_76.hex_d3.Thm_Formalism_FourierDecayAlt_P_TLA_L1_kMat_zero
import Theorems.hex_f3.hex_64.Thm_Formalism_FourierDecayAlt_P_TLA_L1_kMat_eU
import Theorems.hex_84.hex_52.Thm_Formalism_FourierDecayAlt_P_TLA_L1_kMat_ins
import Theorems.hex_4a.hex_ea.Thm_Formalism_FourierDecayAlt_P_TLA_L1_kMat_of
import Theorems.hex_af.hex_6f.Thm_Formalism_FourierDecayAlt_P_TLA_L1_eU_comm_io
import Theorems.hex_a8.hex_ff.Thm_Formalism_FourierDecayAlt_P_TLA_L1_comm_kap
import Theorems.hex_39.hex_57.Thm_Formalism_FourierDecayAlt_P_TLA_L1_comm_tz
import Theorems.hex_b8.hex_da.Thm_Formalism_FourierDecayAlt_P_TLA_L1_commute_level_zero_element
import Theorems.hex_6e.hex_6b.Thm_Formalism_FourierDecayAlt_P_TLA_L1_dSpan_gen
import Theorems.hex_b0.hex_f1.Thm_Formalism_FourierDecayAlt_P_TLA_L1_dSpan_phi
import Theorems.hex_73.hex_20.Thm_Formalism_FourierDecayAlt_P_TLA_L1_dSpan_phitau
import Theorems.hex_d0.hex_b0.Thm_Formalism_FourierDecayAlt_P_TLA_L1_dSpan_mul_right
import Theorems.hex_25.hex_b5.Thm_Formalism_FourierDecayAlt_P_TLA_L1_dSpan_mul_left
import Theorems.hex_31.hex_1d.Thm_Formalism_FourierDecayAlt_P_TLA_L1_ins_up
import Theorems.hex_50.hex_c9.Thm_Formalism_FourierDecayAlt_P_TLA_L1_ins_low
import Theorems.hex_33.hex_8c.Thm_Formalism_FourierDecayAlt_P_TLA_L1_eU_sum
import Theorems.hex_6d.hex_c8.Thm_Formalism_FourierDecayAlt_P_TLA_L1_plus_id
import Theorems.hex_89.hex_c6.Thm_Formalism_FourierDecayAlt_P_TLA_L1_minus_id
import Theorems.hex_4e.hex_28.Thm_Formalism_FourierDecayAlt_P_TLA_L1_x_kMat
import Theorems.hex_14.hex_a8.Thm_Formalism_FourierDecayAlt_P_Fr2_mem_inv
import Theorems.hex_c2.hex_9e.Thm_Formalism_FourierDecayAlt_P_Fr9_commute_level_zero_element
import Theorems.hex_42.hex_be.Thm_Formalism_FourierDecayAlt_P_Mx2_ec
import Theorems.hex_38.hex_3d.Thm_Formalism_FourierDecayAlt_P_Mx4_ec
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_6b.hex_00.Thm_Formalism_FourierDecayAlt_P_admissible_rec_of_admissible
import Theorems.hex_dc.hex_23.Thm_Formalism_FourierDecayAlt_P_ee_conjugation
import Theorems.hex_cd.hex_8d.Thm_Formalism_FourierDecayAlt_P_frame_free_of_new_position
import Theorems.hex_07.hex_2d.Thm_Formalism_FourierDecayAlt_P_frame_of_admissible_word
import Theorems.hex_55.hex_c6.Thm_Formalism_FourierDecayAlt_P_minus_letter_last_entry


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.TLA Formalism.FourierDecayAlt.P.TLA.L1
open Matrix Formalism.FourierDecayAlt.R Formalism.FourierDecayAlt.Wd Formalism.FourierDecayAlt.Fr Formalism.FourierDecayAlt.TL
variable {A S : Type} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A] [Fintype S] [DecidableEq S] {r : ℕ}
namespace Formalism.FourierDecayAlt.P.TLA.L1
theorem _root_.solution (L : LevelData A r) (st : Start A) (hL : IsStarLevel L) (hst : IsLevelStart L st)
    (w : List (Letter ℂ S)) (hA : admitted st w) :
    kMat st (ofWord L st w).c ∧ kMat st (ofWord L st w).ci ∧
    ∀ Y ∈ (ofWord L st w).inv, Y + 1 ∈ (ofWord L st w).inv →
      (ofWord L st w).l L Y - (st.frame : FrameData S A).l L Y ∈
        dSpan st ((st.frame : FrameData S A).l L Y) (kapL L) (tz L) := by
  induction w with
  | nil =>
    refine ⟨kMat_one, kMat_one, fun Y _ _ => ?_⟩
    rw [show ofWord L st ([] : List (Letter ℂ S)) = st.frame from rfl, sub_self]
    exact zero_mem _
  | cons l w ih =>
    have hA0 := hA
    obtain ⟨hnd, hre, hpt, hpw⟩ := hA
    have hnd' : l.intersection_update_fsHerm_neg_one ∉ w.map Letter.intersection_update_fsHerm_neg_one ∧ (w.map Letter.intersection_update_fsHerm_neg_one).Nodup :=
      List.nodup_cons.mp (by simpa only [List.map_cons] using hnd)
    have hpw' := List.pairwise_cons.mp hpw
    have hAw : admitted st w :=
      ⟨hnd'.2, fun l' h => hre l' (by simp [h]), fun l' h => hpt l' (by simp [h]), hpw'.2⟩
    obtain ⟨ihc, ihci, ihl⟩ := ih hAw
    have hfr : IsFrame L (ofWord L st w) := Formalism.FourierDecayAlt.P.frame_of_admissible_word A S r L st w hL hst hAw
    obtain ⟨p0, p1, pm1, -, -⟩ := hpt l (by simp)
    have hd := hpw'.1
    have m0 : l.pt ∈ (ofWord L st w).inv := Formalism.FourierDecayAlt.P.Fr2.mem_inv L st w _ p0 (fun l' hl' =>
      ⟨fun e => hd l' hl' 0 (by norm_num) (by push_cast; linear_combination e),
       fun e => hd l' hl' 1 (by norm_num) (by push_cast; linear_combination e),
       fun e => hd l' hl' (-1) (by norm_num) (by push_cast; linear_combination e)⟩)
    have m1 : l.pt + 1 ∈ (ofWord L st w).inv := Formalism.FourierDecayAlt.P.Fr2.mem_inv L st w _ p1 (fun l' hl' =>
      ⟨fun e => hd l' hl' (-1) (by norm_num) (by push_cast; linear_combination e),
       fun e => hd l' hl' 0 (by norm_num) (by push_cast; linear_combination e),
       fun e => hd l' hl' (-2) (by norm_num) (by push_cast; linear_combination e)⟩)
    have mm1 : l.pt - 1 ∈ (ofWord L st w).inv := Formalism.FourierDecayAlt.P.Fr2.mem_inv L st w _ pm1 (fun l' hl' =>
      ⟨fun e => hd l' hl' 1 (by norm_num) (by push_cast; linear_combination e),
       fun e => hd l' hl' 2 (by norm_num) (by push_cast; linear_combination e),
       fun e => hd l' hl' 0 (by norm_num) (by push_cast; linear_combination e)⟩)
    have hr : star l.pt = l.pt := hre l (by simp)
    have hr1 : star (l.pt + 1) = l.pt + 1 := by rw [star_add, hr, star_one]
    have hrm : star (l.pt - 1) = l.pt - 1 := by rw [star_sub, hr, star_one]
    obtain ⟨hx, hxi⟩ := x_kMat L st w
    have hrec := Formalism.FourierDecayAlt.P.admissible_rec_of_admissible A S r L st (l :: w) hA0
    have h01 := eU_sum (A := A) l.intersection_update_fsHerm_neg_one
    have kE : ∀ i j, kapL L * (eU l.intersection_update_fsHerm_neg_one i j : SlopeTestRemainingChoices S A) = eU l.intersection_update_fsHerm_neg_one i j * kapL L := fun i j => (eU_comm_io _ _ _ _).eq
    have tE : ∀ i j, tz L * (eU l.intersection_update_fsHerm_neg_one i j : SlopeTestRemainingChoices S A) = eU l.intersection_update_fsHerm_neg_one i j * tz L := fun i j => (eU_comm_io _ _ _ _).eq
    by_cases hp : l.plus
    · have e : ofWord L st (l :: w) = (ofWord L st w).plus L l.intersection_update_fsHerm_neg_one l.pt := by simp [ofWord, hp]
      rw [e]
      refine ⟨?_, ?_, fun Y hY hY1 => ?_⟩
      · exact kMat_mul ihc (kMat_ins _ (kMat_of (kMat_smul _ (hxi _ p1 hr1)) kMat_zero kMat_zero (hx _ hr)))
      · exact kMat_mul ihci (kMat_ins _ (kMat_of (kMat_smul _ (hx _ hr1)) kMat_zero kMat_zero (hxi _ p0 hr)))
      · obtain ⟨hYf, hne0, -⟩ := hY
        obtain ⟨hY1f, -⟩ := hY1
        have ec := Formalism.FourierDecayAlt.P.ee_conjugation A S r L (ofWord L st w) Y l.pt hfr hYf hY1f m0 m1
          (fun h => hne0 (by rw [h, sub_self]))
        have hDD : (ofWord L st w).DD Y l.pt = (ofWord L st w).xi l.pt * (ofWord L st w).ee Y * (ofWord L st w).x l.pt -
            (ofWord L st w).ee Y := by
          have := sub_eq_iff_eq_add.mp ec
          rw [this]; abel
        have hl' : ((ofWord L st w).plus L l.intersection_update_fsHerm_neg_one l.pt).l L Y = io (L.l0 Y) + kapL L *
            ins l.intersection_update_fsHerm_neg_one !![(ofWord L st w).ee Y - (ofWord L st w).DD Y l.pt + tz L, -((Y - l.pt)⁻¹ • 1);
              0, (ofWord L st w).xi l.pt * (ofWord L st w).ee Y * (ofWord L st w).x l.pt] := rfl
        have hxk := hx _ hr
        have hxik := hxi _ p0 hr
        rw [hl', ins_up, hDD, plus_id _ _ _ _ _ _ _ _ _ _ _ h01 (kE 0 0) (kE 0 1) (kE 1 1) (tE 0 0)
          (hfr.x_xi _ m0).2 (commute_level_zero_element hst Y hxik).eq (comm_kap hst hxik).eq]
        have hδ := ihl Y hYf hY1f
        refine add_mem hδ (add_mem (add_mem (dSpan_phitau (kMat_eU _ _ _))
          (dSpan_phi (kMat_mul (kMat_eU _ _ _) (kMat_neg (kMat_smul _ kMat_one))))) ?_)
        refine dSpan_mul_left ?_ (kMat_sub (kMat_eU _ _ _) (kMat_eU _ _ _)) (comm_kap hst (kMat_sub (kMat_eU _ _ _)
          (kMat_eU _ _ _))) (comm_tz hst (kMat_sub (kMat_eU _ _ _) (kMat_eU _ _ _)))
        refine sub_mem (add_mem ?_ (dSpan_mul_right (dSpan_mul_left hδ hxik (comm_kap hst hxik) (comm_tz hst hxik)) hxk)) hδ
        have := dSpan_gen (X := (st.frame : FrameData S A).l L Y) (φ := kapL L) (τ := tz L) hxik hxk kMat_one
        rwa [mul_one] at this
    · have e : ofWord L st (l :: w) = (ofWord L st w).minus L l.intersection_update_fsHerm_neg_one l.pt := by simp [ofWord, hp]
      rw [e]
      refine ⟨?_, ?_, fun Y hY hY1 => ?_⟩
      · exact kMat_mul ihc (kMat_ins _ (kMat_of (kMat_smul _ (hxi _ pm1 hrm)) kMat_zero kMat_zero (hx _ hr)))
      · exact kMat_mul ihci (kMat_ins _ (kMat_of (kMat_smul _ (hx _ hrm)) kMat_zero kMat_zero (hxi _ p0 hr)))
      · have hq : (ofWord L st w).q (l.pt - 1) ≠ 0 := by
          have := hrec.2.2.2.2.2
          simp only [hp, if_false, Bool.false_eq_true] at this
          exact this.2
        have hfree := Formalism.FourierDecayAlt.P.frame_free_of_new_position A S r L st w l.intersection_update_fsHerm_neg_one hnd'.1
        have ml := Formalism.FourierDecayAlt.P.minus_letter_last_entry A S r L (ofWord L st w) l.intersection_update_fsHerm_neg_one l.pt
          ⟨hL, hfr, hfree, hr, m0, m1, mm1, hq⟩ Y hY hY1
        obtain ⟨hYf, -⟩ := hY
        obtain ⟨hY1f, -⟩ := hY1
        have hl' : ((ofWord L st w).minus L l.intersection_update_fsHerm_neg_one l.pt).l L Y = io (L.l0 Y) + kapL L *
            ((ofWord L st w).minus L l.intersection_update_fsHerm_neg_one l.pt).ee Y := rfl
        rw [hl', ml, ins_low, minus_id _ _ _ _ _ _ _ _ _ h01 (kE 0 0) (kE 1 1) (tE 1 1)]
        have hδ := ihl Y hYf hY1f
        refine add_mem hδ (add_mem (dSpan_phi (kMat_mul (kMat_eU _ _ _) (kMat_neg (kMat_smul _
          (kMat_mul (hxi _ p0 hr) (hxi _ pm1 hrm)))))) (dSpan_phitau (kMat_eU _ _ _)))
end Formalism.FourierDecayAlt.P.TLA.L1
