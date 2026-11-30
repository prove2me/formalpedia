-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.coarse_degree_ratio_consecutive
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T19:44:52.307212+00:00
-- url     : https://prove2.me/submissions/58d556c4-dfcd-4125-a20f-54b428a1d2e9

import Definitions.hex_1f.hex_62.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CountLow
import Definitions.hex_83.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_SegmentChainDegreeEven
import Definitions.hex_c8.hex_1c.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_CoarseDegreeRatioConsecutive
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
open Formalism.MainNotions.G Finset
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution {C0 Cde CE1 CE2 H : ℝ} {X : Loc} (hs : Std C0 Cde CE1 CE2 H X) (hH : 1 ≤ H) (j : Fin (numSeg X.TT))
    (rz ry : Fin (segS X.TT j) → Fin (X.m + 1) → ℕ)
    (hd : DigitsOK X.p (X.seg C0 CE1 CE2 j) (segATop X.TT X.aT j) (digitBlock rz ry))
    (l l' : Fin (segS X.TT j)) (hll : l.val + 1 = l'.val) :
    (X.p : ℝ) ^ 2 * (clA C0 CE1 CE2 X j rz ry l : ℝ) ≤ 2 * (clA C0 CE1 CE2 X j rz ry l' : ℝ) := by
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
  have cb := coarse_bounds (X.bT (segPos X.TT j l)) P (rz l) (fun c => (hd.1 l c).1) (hd.2.1 l).1 (hd.2.1 l).2
  have cb' := coarse_bounds (X.bT (segPos X.TT j l')) P' (rz l') (fun c => (hd.1 l' c).1) (hd.2.1 l').1 (hd.2.1 l').2
  have wb := hs.winB _ (pos_mem X.TT j l).1
  have wb' := hs.winB _ (pos_mem X.TT j l').1
  have hbe := hs.beLe
  have hbe0 := hs.be0
  have hde := hs.de6
  have hLK := hs.LaK
  have hk5 := hs.k5
  have hkQ := hs.kQ hH
  have hb := hs.bpos
  have hQ1 := hs.Q1
  have eA : (clA C0 CE1 CE2 X j rz ry l : ℝ) = (((X.bT (segPos X.TT j l) - ∑ c, rz l c) / P : ℕ) : ℝ) := rfl
  have eA' : (clA C0 CE1 CE2 X j rz ry l' : ℝ) = (((X.bT (segPos X.TT j l') - ∑ c, rz l' c) / P' : ℕ) : ℝ) := rfl
  rw [eA, eA']
  have hA0 : (0 : ℝ) ≤ (((X.bT (segPos X.TT j l) - ∑ c, rz l c) / P : ℕ) : ℝ) := Nat.cast_nonneg _
  generalize (((X.bT (segPos X.TT j l) - ∑ c, rz l c) / P : ℕ) : ℝ) = A at cb hA0 ⊢
  generalize (((X.bT (segPos X.TT j l') - ∑ c, rz l' c) / P' : ℕ) : ℝ) = A' at cb' ⊢
  have hbe1 : be X C0 ≤ 1 / 12 := by
    have : 0 ≤ 18 * (X.N1 : ℝ) * X.La C0 / X.k := by
      have := hs.La1; have : (0 : ℝ) < X.k := by linarith
      positivity
    linarith

  have hkP : X.k * (P' : ℝ) ≤ X.b' / 12 := by
    have h1 : X.k * (P' : ℝ) ≤ X.k * X.Q := mul_le_mul_of_nonneg_left (le_trans hPQ' hQ) (by linarith)
    have h2 : X.k ^ 3 * X.Q ≤ X.b' := hkQ
    have h3 : 12 * (X.k * X.Q) ≤ X.k ^ 3 * X.Q := by
      have h12 : (12 : ℝ) ≤ X.k ^ 2 := by nlinarith
      nlinarith [mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ X.k) (by linarith : (0:ℝ) ≤ X.Q)) (by linarith : (0:ℝ) ≤ X.k ^ 2 - 12)]
    linarith
  have hkk : ((X.m : ℝ) + 1) = X.k := rfl
  rw [hkk] at cb'

  have e1 : (X.p : ℝ) ^ 2 * A * P' ≤ X.b' * (1 + be X C0) := by
    calc (X.p : ℝ) ^ 2 * A * P' = A * ((X.p : ℝ) ^ 2 * P') := by ring
      _ ≤ A * P := mul_le_mul_of_nonneg_left hPPr hA0
      _ ≤ _ := le_trans cb.1 wb.2
  have e2 : X.b' * (1 - be X C0) - X.k * P' < A' * P' := by linarith [cb'.2, wb'.1]
  have hP'pos : (0 : ℝ) < P' := hP0'
  have hbb := mul_le_mul_of_nonneg_left hbe1 hb.le
  have key : (X.p : ℝ) ^ 2 * A * P' ≤ 2 * A' * P' := by linarith
  have := le_of_mul_le_mul_right (show (X.p : ℝ) ^ 2 * A * P' ≤ 2 * A' * P' from key) hP'pos
  linarith
end Formalism.MainNotions.ColumnSystems.Pf
