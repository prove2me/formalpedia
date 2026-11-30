-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.coarse_threshold_ratio_consecutive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T22:12:16.762521+00:00
-- url     : https://prove2.me/submissions/62fbd203-3100-47f5-9f62-c1213296ebad

import Definitions.hex_ae.hex_db.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreesLargeOfStd
import Definitions.hex_5a.hex_79.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseThresholdRatioConsecutive
import Theorems.hex_ba.hex_ae.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_Q1
import Theorems.hex_69.hex_25.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_k5
import Theorems.hex_7e.hex_0b.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_kQ
import Theorems.hex_52.hex_d0.Thm_Formalism_MainNotions_ColumnSystems_Pf_Std_levels
import Theorems.hex_82.hex_ac.Thm_Formalism_MainNotions_ColumnSystems_Pf_coarse_bounds
import Theorems.hex_47.hex_a6.Thm_Formalism_MainNotions_ColumnSystems_Pf_dist_odd
import Theorems.hex_c3.hex_5e.Thm_Formalism_MainNotions_ColumnSystems_Pf_dist_pos_lt
import Theorems.hex_6e.hex_f1.Thm_Formalism_MainNotions_ColumnSystems_Pf_dist_strictMono
import Theorems.hex_3c.hex_a6.Thm_Formalism_MainNotions_ColumnSystems_Pf_pos_mem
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
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 Cde CE1 CE2 H : ℝ} {X : Loc} (hs : Std C0 Cde CE1 CE2 H X) (hH : 1 ≤ H) (j : Fin (numSeg X.TT))
    (rz ry : Fin (segS X.TT j) → Fin (X.m + 1) → ℕ)
    (hd : DigitsOK X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (digitBlock rz ry))
    (l l' : Fin (segS X.TT j)) (hll : l.val + 1 = l'.val) :
    (X.p : ℝ) ^ 2 * (clC C0 CE1 CE2 X j rz ry l : ℝ) ≤ 2 * (clC C0 CE1 CE2 X j rz ry l' : ℝ) := by
  have hm := dist_strictMono X.TT j (show l < l' from Fin.lt_def.mpr (by omega))
  have ho1 := dist_odd hs.nEven X.TT j l
  have ho2 := dist_odd hs.nEven X.TT j l'
  have hlt := (dist_pos_lt X.TT j l').2
  obtain ⟨k1, hk1⟩ := ho1
  obtain ⟨k2, hk2⟩ := ho2
  have hdd : (segDists X.TT j).get l + 2 ≤ (segDists X.TT j).get l' := by omega
  set P := X.p ^ (segG X.TT j - (segDists X.TT j).get l) with hP
  set P' := X.p ^ (segG X.TT j - (segDists X.TT j).get l') with hP'
  have hp1 : 1 ≤ X.p := by have := hs.p5; omega
  have hPP : X.p ^ 2 * P' ≤ P := by
    rw [hP, hP', ← pow_add]
    exact Nat.pow_le_pow_right hp1 (by omega)
  have hPPr : (X.p : ℝ) ^ 2 * (P' : ℝ) ≤ (P : ℝ) := by exact_mod_cast hPP
  obtain ⟨hP0, -, -, hQ, hPQ⟩ := hs.levels j l
  obtain ⟨hP0', -, -, -, hPQ'⟩ := hs.levels j l'
  have cb := coarse_bounds (X.aT (segPos X.TT j l)) P (ry l) (fun c => (hd.1 l c).2) (hd.2.2 l).1 (hd.2.2 l).2
  have cb' := coarse_bounds (X.aT (segPos X.TT j l')) P' (ry l') (fun c => (hd.1 l' c).2) (hd.2.2 l').1 (hd.2.2 l').2
  have wa := hs.winA _ (pos_mem X.TT j l).1
  have wa' := hs.winA _ (pos_mem X.TT j l').1
  have hk5 := hs.k5
  have hkQ := hs.kQ hH
  have hb := hs.bpos
  have hY := hs.Y1
  have eC : (clC C0 CE1 CE2 X j rz ry l : ℝ) = (((X.aT (segPos X.TT j l) - ∑ c, ry l c) / P : ℕ) : ℝ) := rfl
  have eC' : (clC C0 CE1 CE2 X j rz ry l' : ℝ) = (((X.aT (segPos X.TT j l') - ∑ c, ry l' c) / P' : ℕ) : ℝ) := rfl
  rw [eC, eC']
  have hC0 : (0 : ℝ) ≤ (((X.aT (segPos X.TT j l) - ∑ c, ry l c) / P : ℕ) : ℝ) := Nat.cast_nonneg _
  generalize (((X.aT (segPos X.TT j l) - ∑ c, ry l c) / P : ℕ) : ℝ) = C at cb hC0 ⊢
  generalize (((X.aT (segPos X.TT j l') - ∑ c, ry l' c) / P' : ℕ) : ℝ) = C' at cb' ⊢
  have hkk : ((X.m : ℝ) + 1) = X.k := rfl
  rw [hkk] at cb'
  have hk0 : (0 : ℝ) < X.k := by linarith
  have hkP : X.k * (P' : ℝ) ≤ X.b' / 25 := by
    have h1 : X.k * (P' : ℝ) ≤ X.k * X.Q := mul_le_mul_of_nonneg_left (le_trans hPQ' hQ) hk0.le
    have hQ1 := hs.Q1
    have h3 : 25 * (X.k * X.Q) ≤ X.k ^ 3 * X.Q := by
      have h25 : (25 : ℝ) ≤ X.k ^ 2 := by nlinarith
      nlinarith [mul_nonneg (mul_nonneg hk0.le (by linarith : (0:ℝ) ≤ X.Q)) (by linarith : (0:ℝ) ≤ X.k ^ 2 - 25)]
    linarith
  have ha0 : (0 : ℝ) ≤ X.a := by linarith [wa.1, (Nat.cast_nonneg _ : (0:ℝ) ≤ (X.aT (segPos X.TT j l) : ℝ))]
  have hwin : (X.a : ℝ) * (1 + 2 / (X.k * X.Y)) ≤ X.a * (7 / 5) := by
    have : 2 / (X.k * X.Y) ≤ 2 / 5 := by
      apply div_le_div_of_nonneg_left (by norm_num) (by norm_num)
      nlinarith
    nlinarith
  have e1 : (X.p : ℝ) ^ 2 * C * P' ≤ X.a * (7 / 5) := by
    calc (X.p : ℝ) ^ 2 * C * P' = C * ((X.p : ℝ) ^ 2 * P') := by ring
      _ ≤ C * P := mul_le_mul_of_nonneg_left hPPr hC0
      _ ≤ _ := le_trans cb.1 (le_trans wa.2 hwin)
  have e2 : (X.a : ℝ) - X.k * P' < C' * P' := lt_of_le_of_lt (sub_le_sub_right wa'.1 _) cb'.2
  have hP'pos : (0 : ℝ) < P' := hP0'
  have hab : X.b' ≤ (X.a : ℝ) := by
    have h1 := hs.pab
    have h5 : (5 : ℝ) ≤ (X.p : ℝ) := by exact_mod_cast hs.p5
    rw [lt_div_iff₀ hb] at h1
    have h6 : (1 : ℝ) * X.b' ≤ (X.p : ℝ) * X.b' := mul_le_mul_of_nonneg_right (by linarith only [h5]) hb.le
    linarith only [h1, h6]
  have key : (X.p : ℝ) ^ 2 * C * P' ≤ 2 * C' * P' := by linarith only [e1, e2, hkP, hab]
  exact le_of_mul_le_mul_right key hP'pos
end Formalism.MainNotions.ColumnSystems.Pf
