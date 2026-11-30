-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.coarse_degree_alternative
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:30:53.505134+00:00
-- url     : https://prove2.me/submissions/e07bf992-d75b-4d6d-ac03-a23906e37a84

import Definitions.hex_5a.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_FamilyFourthBound
import Definitions.hex_4b.hex_2d.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentStatementHolds
import Definitions.hex_8f.hex_a1.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdLowerBounds
import Definitions.hex_f1.hex_dc.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeAlternative
import Theorems.hex_82.hex_ac.Thm_Formalism_MainNotions_ColumnSystems_Pf_coarse_bounds
import Theorems.hex_43.hex_c1.Thm_Formalism_MainNotions_ColumnSystems_Pf_dich_S
import Theorems.hex_2b.hex_bd.Thm_Formalism_MainNotions_ColumnSystems_Pf_dich_U
import Theorems.hex_1e.hex_c0.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_eps0
import Theorems.hex_00.hex_10.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_kQeps
import Theorems.hex_52.hex_d0.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_levels
import Theorems.hex_fa.hex_bd.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_apos
import Theorems.hex_69.hex_25.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_k5
import Theorems.hex_47.hex_a6.Thm_Formalism_MainNotions_ColumnSystems_Pf_dist_odd
import Theorems.hex_3c.hex_a6.Thm_Formalism_MainNotions_ColumnSystems_Pf_pos_mem
import Theorems.hex_4d.hex_ef.Thm_Formalism_MainNotions_ColumnSystems_Pf_sigma_iff
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
variable {C0 Cde CE1 CE2 H : ℝ} {X : Loc}
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (hH : 1 ≤ H) (h : Std C0 Cde CE1 CE2 H X) (j : Fin (numSeg X.TT))
    (b : SegBlock (segS X.TT j) X.m)
    (hd : DigitsOK X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) b) (i : Fin (segS X.TT j)) :
    ((i : ℕ) < (X.seg C0 CE1 CE2 j).sigma →
      (coarseA X.p (X.seg C0 CE1 CE2 j) b i : ℝ) * (1 + X.de C0 Cde) < ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ)) ∧
    ((X.seg C0 CE1 CE2 j).sigma ≤ (i : ℕ) →
      ((X.seg C0 CE1 CE2 j).A0 X.p : ℝ) < (coarseA X.p (X.seg C0 CE1 CE2 j) b i : ℝ) * (1 - X.de C0 Cde)) := by
  have hodd := dist_odd h.nEven X.TT j i
  have hmem := (pos_mem X.TT j i).1
  obtain ⟨hb1, hb2⟩ := h.winB _ hmem
  obtain ⟨hP0, hpd0, hQj, hQ, hPQ⟩ := h.levels j i
  have hcb := coarse_bounds (X.bT (segPos X.TT j i)) (X.p ^ (segG X.TT j - (segDists X.TT j).get i)) (b.rz i)
    (fun c => (hd.1 i c).1) (hd.2.1 i).1 (hd.2.1 i).2
  have hsig := sigma_iff X.p (by have := h.p5; omega) X.TT X.bT X.a X.b' X.Y (X.La C0) (X.E0 C0 CE1 CE2) j i
  have hband := h.band _ hodd
  have hde : 40 * eps X C0 ≤ X.de C0 Cde := by
    have := h.LaK
    unfold eps
    calc 40 * (X.N1 * X.La C0 / X.k) = 40 * X.N1 * X.La C0 / X.k := by ring
      _ ≤ _ := this
  have hbe : be X C0 ≤ X.de C0 Cde / 2 - 18 * eps X C0 := by
    have := h.beLe
    unfold eps
    calc be X C0 ≤ X.de C0 Cde / 2 - 18 * X.N1 * X.La C0 / X.k := this
      _ = _ := by ring
  have hde0 : 0 ≤ X.de C0 Cde := by linarith [h.eps0]
  have hab0 : 0 < (X.a : ℝ) / X.b' := div_pos h.apos h.bpos
  have hk0 : 0 < X.k := by linarith [h.k5]
  constructor
  · intro hi
    have hlt : (X.p : ℝ) ^ ((segDists X.TT j).get i) < (X.a : ℝ) / X.b' := hsig.1 hi
    have hS : (X.p : ℝ) ^ ((segDists X.TT j).get i) < (X.a : ℝ) / X.b' * (1 - 2 * X.de C0 Cde) := by
      by_contra hcon
      exact hband ⟨not_lt.1 hcon, by nlinarith⟩
    exact dich_S (Q := X.Q) (E0 := X.E0 C0 CE1 CE2) h.apos h.bpos hP0 hpd0 hQj hQ h.eps0 hde h.de6 hbe h.be0 h.N5 hb2
      hcb.1 (Int.sub_one_lt_floor _) hS
  · intro hi
    have hge : (X.a : ℝ) / X.b' ≤ (X.p : ℝ) ^ ((segDists X.TT j).get i) :=
      not_lt.1 (fun hc => absurd (hsig.2 hc) (not_lt.2 hi))
    have hU : (X.a : ℝ) / X.b' * (1 + 2 * X.de C0 Cde) < (X.p : ℝ) ^ ((segDists X.TT j).get i) := by
      by_contra hcon
      exact hband ⟨by nlinarith, not_lt.1 hcon⟩
    have hkP : X.k * ((X.p ^ (segG X.TT j - (segDists X.TT j).get i) : ℕ) : ℝ) ≤ eps X C0 * X.b' :=
      le_trans (mul_le_mul_of_nonneg_left (le_trans hPQ hQ) hk0.le) (h.kQeps hH)
    exact dich_U (k := X.k) (E0 := X.E0 C0 CE1 CE2) h.bpos hP0 hpd0 hQj h.eps0 hde h.de6 hbe h.E0nn hb1 hkP
      hcb.2 (Int.floor_le _) hU
end Formalism.MainNotions.ColumnSystems.Pf
