-- Prove2me | solution 1 for GoldenRatioVI.lemma_2_steps_bounded_separated
-- status  : ACCEPTED   (disprove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:33:11.150916+00:00
-- url     : https://prove2.me/submissions/5cf6f0f4-d4ea-42b0-b982-98929f5d5e67

import Mathlib
import Definitions.hex_a2.hex_71.Def_GoldenRatioVI_IsProperConvexLsc
import Definitions.hex_bc.hex_57.Def_GoldenRatioVI_IsMonotoneOn
import Definitions.hex_6d.hex_84.Def_GoldenRatioVI_IsVISolution
import Definitions.hex_53.hex_0f.Def_GoldenRatioVI_IsEGRAALRun

open Filter Topology

namespace GRCex

noncomputable def Fc (x : ℝ) : ℝ := 2 - 1 / x ^ 2

noncomputable def P (w l : ℝ) : ℝ := (w + Real.sqrt (w ^ 2 + 4 * l)) / 2

theorem P_spec (w l : ℝ) (hl : 0 < l) : 0 < P w l ∧ P w l ^ 2 - w * P w l - l = 0 := by
  have h0 : 0 ≤ w ^ 2 + 4 * l := by positivity
  have hs := Real.sq_sqrt h0
  have hsq : 0 ≤ Real.sqrt (w ^ 2 + 4 * l) := Real.sqrt_nonneg _
  have hgt : |w| < Real.sqrt (w ^ 2 + 4 * l) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) (by linarith)
  refine ⟨?_, ?_⟩
  · unfold P
    have := neg_abs_le w
    linarith
  · unfold P
    nlinarith

theorem P_le (w l : ℝ) (hw : w < 0) (hl : 0 < l) : P w l ≤ l / (-w) := by
  obtain ⟨hp, he⟩ := P_spec w l hl
  rw [le_div_iff₀ (by linarith)]
  nlinarith [sq_nonneg (P w l)]

theorem P_ge (w l : ℝ) (hw : w < 0) (hl : 0 < l) (h : -w + l < 1) : l ≤ P w l := by
  obtain ⟨hp, he⟩ := P_spec w l hl
  by_contra hc
  push Not at hc
  nlinarith [mul_lt_mul_of_pos_left hc hp]

/-- `P w l` minimizes `l * (-log x) + (x - w)^2/2` over `x > 0`. -/
theorem P_min (w l x : ℝ) (hl : 0 < l) (hx : 0 < x) :
    l * (-Real.log (P w l)) + (P w l - w) ^ 2 / 2 ≤ l * (-Real.log x) + (x - w) ^ 2 / 2 := by
  obtain ⟨hp, he⟩ := P_spec w l hl
  set p := P w l
  have hlog : Real.log x - Real.log p ≤ x / p - 1 := by
    rw [← Real.log_div hx.ne' hp.ne']
    exact Real.log_le_sub_one_of_pos (div_pos hx hp)
  have hlp : l = p * (p - w) := by linarith
  have key : l * (Real.log x - Real.log p) ≤ (p - w) * (x - p) := by
    have : l * (x / p - 1) = (p - w) * (x - p) := by
      rw [hlp]; field_simp
    calc l * (Real.log x - Real.log p) ≤ l * (x / p - 1) := mul_le_mul_of_nonneg_left hlog hl.le
      _ = _ := this
  nlinarith [sq_nonneg (x - p)]

theorem Fc_sub (a b : ℝ) : Fc b - Fc a = 1 / a ^ 2 - 1 / b ^ 2 := by
  unfold Fc; ring

end GRCex


namespace GRCex

/-- The invariant at a stage: `s = -zbar_n`, `l = lam_n`, `a = z_n`, `b = z_{n+1}`, `t = theta_n`. -/
def Inv (s l a b t : ℝ) : Prop :=
  0 < s ∧ s ≤ 1 / 4 ∧ 0 < l ∧ l ≤ s ^ 4 ∧ 0 < b ∧ b ≤ 2 * l / s ∧ l ≤ b ∧
    0 < a ∧ b ≤ a / 2 ∧ 0 < t ∧ t * a ^ 2 ≤ l

theorem mid_bound (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hba : b ≤ a / 2) :
    (b - a) ^ 2 / (Fc b - Fc a) ^ 2 ≤ 16 * a ^ 2 * b ^ 4 / 9 := by
  rw [Fc_sub]
  have hb2 : 0 < b ^ 2 := by positivity
  have ha2 : 0 < a ^ 2 := by positivity
  have h4 : 4 * b ^ 2 ≤ a ^ 2 := by nlinarith
  have hdiff : 3 / (4 * b ^ 2) ≤ 1 / b ^ 2 - 1 / a ^ 2 := by
    rw [div_sub_div _ _ hb2.ne' ha2.ne', div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hb2 ha2]
  have hpos : 0 < 3 / (4 * b ^ 2) := by positivity
  have hsq : (3 / (4 * b ^ 2)) ^ 2 ≤ (1 / a ^ 2 - 1 / b ^ 2) ^ 2 := by
    have : (1 / a ^ 2 - 1 / b ^ 2) ^ 2 = (1 / b ^ 2 - 1 / a ^ 2) ^ 2 := by ring
    rw [this]; exact pow_le_pow_left₀ hpos.le hdiff 2
  have hnum : (b - a) ^ 2 ≤ a ^ 2 := by nlinarith
  calc (b - a) ^ 2 / (1 / a ^ 2 - 1 / b ^ 2) ^ 2 ≤ a ^ 2 / (3 / (4 * b ^ 2)) ^ 2 :=
        div_le_div₀ ha2.le hnum (by positivity) hsq
    _ = 16 * a ^ 2 * b ^ 4 / 9 := by field_simp; ring

theorem push_aux (s l b l' s' : ℝ) (hs : 0 < s) (hs4 : s ≤ 1 / 4) (hl : 0 < l) (hls : l ≤ s ^ 4)
    (hlb : l ≤ b) (hl'2 : l' * s ^ 4 ≤ 32 / 3 * l ^ 4) (hD : s / 4 ≤ s' / 2) :
    l' / b ^ 2 ≤ s' / 2 := by
  have hb : 0 < b := by linarith
  rw [div_le_iff₀ (by positivity)]
  have hlb2 : l ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ hl.le hlb 2
  have hl2 : l ^ 2 ≤ s ^ 8 := by
    have := pow_le_pow_left₀ hl.le hls 2; rw [← pow_mul] at this; simpa using this
  have hs4p : 0 < s ^ 4 := by positivity
  have hB : l' ≤ 32 / 3 * s ^ 4 * l ^ 2 := by
    have h1 : 32 / 3 * l ^ 4 ≤ (32 / 3 * s ^ 4 * l ^ 2) * s ^ 4 := by
      have : (32 / 3 * s ^ 4 * l ^ 2) * s ^ 4 = 32 / 3 * l ^ 2 * s ^ 8 := by ring
      rw [this]
      have : l ^ 4 = l ^ 2 * l ^ 2 := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left hl2 (by positivity : (0:ℝ) ≤ 32 / 3 * l ^ 2)
      linarith
    exact le_of_mul_le_mul_right (le_trans hl'2 h1) hs4p
  have hC : 32 / 3 * s ^ 4 ≤ s' / 2 := by
    have h3 : s ^ 3 ≤ (1/4) ^ 3 := pow_le_pow_left₀ hs.le hs4 3
    have : 32 / 3 * s ^ 4 = (32 / 3 * s ^ 3) * s := by ring
    rw [this]
    have : 32 / 3 * s ^ 3 ≤ 1 / 4 := by norm_num at h3 ⊢; linarith
    have := mul_le_mul_of_nonneg_right this hs.le
    linarith
  calc l' ≤ 32 / 3 * s ^ 4 * l ^ 2 := hB
    _ ≤ s' / 2 * l ^ 2 := mul_le_mul_of_nonneg_right hC (by positivity)
    _ ≤ s' / 2 * b ^ 2 := mul_le_mul_of_nonneg_left hlb2 (by linarith [hC, pow_pos hs 4])

theorem bb_aux (s l b l' s' b' : ℝ) (hs : 0 < s) (hs4 : s ≤ 1 / 4) (hl : 0 < l) (hls : l ≤ s ^ 4)
    (hlb : l ≤ b) (hl'2 : l' * s ^ 4 ≤ 32 / 3 * l ^ 4) (hs'lo : 5 * s / 8 ≤ s')
    (e1 : b' * s' ≤ 2 * l') (hb' : 0 ≤ b') : b' ≤ b / 2 := by
  have e2 : b' * s ≤ 16 / 5 * l' := by
    have := mul_le_mul_of_nonneg_left hs'lo hb'
    linarith
  have hl3 : l ^ 3 ≤ s ^ 12 := by
    have := pow_le_pow_left₀ hl.le hls 3; rw [← pow_mul] at this; simpa using this
  have hs4p : 0 < s ^ 4 := by positivity
  have e4 : l' ≤ 32 / 3 * s ^ 8 * l := by
    have h1 : 32 / 3 * l ^ 4 ≤ (32 / 3 * s ^ 8 * l) * s ^ 4 := by
      have : (32 / 3 * s ^ 8 * l) * s ^ 4 = 32 / 3 * l * s ^ 12 := by ring
      rw [this]
      have : l ^ 4 = l * l ^ 3 := by ring
      rw [this]
      have := mul_le_mul_of_nonneg_left hl3 (by positivity : (0:ℝ) ≤ 32 / 3 * l)
      linarith
    exact le_of_mul_le_mul_right (le_trans hl'2 h1) hs4p
  have e5 : b' * s ≤ (512 / 15 * s ^ 7 * l) * s := by
    have : (512 / 15 * s ^ 7 * l) * s = 16 / 5 * (32 / 3 * s ^ 8 * l) := by ring
    rw [this]
    have := mul_le_mul_of_nonneg_left e4 (by norm_num : (0:ℝ) ≤ 16 / 5)
    linarith
  have e6 : b' ≤ 512 / 15 * s ^ 7 * l := le_of_mul_le_mul_right e5 hs
  have hs7 : s ^ 7 ≤ (1 / 4) ^ 7 := pow_le_pow_left₀ hs.le hs4 7
  have e7 : 512 / 15 * s ^ 7 ≤ 1 / 2 := by norm_num at hs7 ⊢; linarith
  have e8 : 512 / 15 * s ^ 7 * l ≤ 1 / 2 * l := mul_le_mul_of_nonneg_right e7 hl.le
  linarith

theorem th_aux (s l b : ℝ) (hs : 0 < s) (hs4 : s ≤ 1 / 4) (hl : 0 < l) (hls : l ≤ s ^ 4)
    (hb : 0 < b) (hbl' : b * s ≤ 2 * l) : 3 / 2 * b ^ 2 ≤ l := by
  have hb2 : (b * s) ^ 2 ≤ (2 * l) ^ 2 := pow_le_pow_left₀ (by positivity) hbl' 2
  have hs2 : s ^ 4 ≤ s ^ 2 / 16 := by
    have : s ^ 2 ≤ (1/4) ^ 2 := pow_le_pow_left₀ hs.le hs4 2
    have : s ^ 4 = s ^ 2 * s ^ 2 := by ring
    nlinarith [pow_pos hs 2]
  have h6 : 6 * l ≤ s ^ 2 := by linarith
  have hs2p : 0 < s ^ 2 := by positivity
  have : 3 / 2 * b ^ 2 * s ^ 2 ≤ l * s ^ 2 := by
    have e : 3 / 2 * b ^ 2 * s ^ 2 = 3 / 2 * (b * s) ^ 2 := by ring
    rw [e]
    have : 3 / 2 * (2 * l) ^ 2 = l * (6 * l) := by ring
    have h7 : l * (6 * l) ≤ l * s ^ 2 := mul_le_mul_of_nonneg_left h6 hl.le
    linarith
  exact le_of_mul_le_mul_right this hs2p

theorem step (s l a b t l' : ℝ) (hI : Inv s l a b t) (hl' : 0 < l')
    (hl'le : l' ≤ 3 / 2 * t / (4 * l) * ((b - a) ^ 2 / (Fc b - Fc a) ^ 2)) :
    Inv ((2 * s - b) / 3) l' b (P (-((2 * s - b) / 3) - l' * Fc b) l') (l' / l * (3 / 2)) := by
  obtain ⟨hs, hs4, hl, hls, hb, hbl, hlb, ha, hba, ht, hta⟩ := hI
  -- basic size facts
  have hs1 : s ≤ 1 := by linarith
  have hs2 : s ^ 2 ≤ s := by nlinarith
  have hs3 : s ^ 3 ≤ s ^ 2 := by nlinarith [pow_pos hs 2]
  have hs4' : s ^ 4 ≤ s ^ 3 := by nlinarith [pow_pos hs 3]
  have hbl' : b * s ≤ 2 * l := by rwa [le_div_iff₀ hs] at hbl
  have hl_small : l ≤ s ^ 2 / 16 := by
    have : s ^ 4 ≤ s ^ 2 / 16 := by nlinarith [pow_pos hs 2]
    linarith
  have hb_small : b ≤ s / 8 := by nlinarith
  -- bound on l'
  have hmid := mid_bound a b ha hb hba
  have hl'1 : l' ≤ 2 / 3 * b ^ 4 := by
    have h1 : 3 / 2 * t / (4 * l) * ((b - a) ^ 2 / (Fc b - Fc a) ^ 2) ≤
        3 / 2 * t / (4 * l) * (16 * a ^ 2 * b ^ 4 / 9) :=
      mul_le_mul_of_nonneg_left hmid (by positivity)
    have h2 : 3 / 2 * t / (4 * l) * (16 * a ^ 2 * b ^ 4 / 9) = 2 / 3 * (t * a ^ 2 / l) * b ^ 4 := by
      field_simp; ring
    have h3 : t * a ^ 2 / l ≤ 1 := by rw [div_le_one hl]; exact hta
    have h4 : 2 / 3 * (t * a ^ 2 / l) * b ^ 4 ≤ 2 / 3 * b ^ 4 := by
      have := pow_pos hb 4
      nlinarith
    linarith
  have hbs4 : b ^ 4 * s ^ 4 ≤ 16 * l ^ 4 := by
    have := pow_le_pow_left₀ (by positivity) hbl' 4
    nlinarith [this]
  have hl'2 : l' * s ^ 4 ≤ 32 / 3 * l ^ 4 := by nlinarith [pow_pos hs 4]
  -- new s
  set s' := (2 * s - b) / 3 with hs'def
  have hs'lo : 5 * s / 8 ≤ s' := by rw [hs'def]; linarith
  have hs'hi : s' ≤ 2 * s / 3 := by rw [hs'def]; linarith
  have hs'pos : 0 < s' := by linarith
  -- l' tiny
  have hl4 : l ^ 4 ≤ s ^ 16 := by
    have := pow_le_pow_left₀ hl.le hls 4; rw [← pow_mul] at this; simpa using this
  have hl'3 : l' ≤ 32 / 3 * s ^ 12 := by
    have h := hl'2
    have hs4p : 0 < s ^ 4 := by positivity
    have : l' * s ^ 4 ≤ 32 / 3 * s ^ 12 * s ^ 4 := by
      have : s ^ 16 = s ^ 12 * s ^ 4 := by ring
      nlinarith
    exact le_of_mul_le_mul_right this hs4p
  have hs8 : s ^ 8 ≤ (1 / 4) ^ 8 := pow_le_pow_left₀ hs.le hs4 8
  have hl'4 : l' ≤ s' ^ 4 := by
    have h5 : (5 * s / 8) ^ 4 ≤ s' ^ 4 := pow_le_pow_left₀ (by positivity) hs'lo 4
    have h6 : 32 / 3 * s ^ 12 ≤ (5 * s / 8) ^ 4 := by
      have : 32 / 3 * s ^ 12 = (32 / 3 * s ^ 8) * s ^ 4 := by ring
      rw [this]
      have : (5 * s / 8) ^ 4 = (625 / 4096) * s ^ 4 := by ring
      rw [this]
      have : 32 / 3 * s ^ 8 ≤ 625 / 4096 := by norm_num at hs8 ⊢; linarith
      exact mul_le_mul_of_nonneg_right this (by positivity)
    linarith
  -- push condition
  have hb2pos : 0 < b ^ 2 := by positivity
  have hpush : l' / b ^ 2 ≤ s' / 2 := push_aux s l b l' s' hs hs4 hl hls hlb hl'2 (by linarith)
  set w' := -s' - l' * Fc b with hw'def
  have hw'eq : w' = -s' - 2 * l' + l' / b ^ 2 := by
    rw [hw'def]; unfold Fc; ring
  have hw'neg : w' ≤ -s' / 2 := by rw [hw'eq]; linarith
  have hw'neg' : w' < 0 := by linarith
  have hw'lo : -w' ≤ s' + 2 * l' := by
    rw [hw'eq]; have : 0 ≤ l' / b ^ 2 := by positivity
    linarith
  -- new b
  set b' := P w' l' with hb'def
  obtain ⟨hb'pos, _⟩ := P_spec w' l' hl'
  have hb'le : b' ≤ l' / (-w') := P_le w' l' hw'neg' hl'
  have hb'le2 : b' ≤ 2 * l' / s' := by
    calc b' ≤ l' / (-w') := hb'le
      _ ≤ l' / (s' / 2) := div_le_div_of_nonneg_left hl'.le (by linarith) (by linarith)
      _ = 2 * l' / s' := by field_simp
  have hl'small : l' ≤ 1 / 256 := by
    have : s' ^ 4 ≤ (1 / 4) ^ 4 := pow_le_pow_left₀ hs'pos.le (by linarith) 4
    norm_num at this; linarith
  have hb'ge : l' ≤ b' := P_ge w' l' hw'neg' hl' (by linarith)
  -- b' ≤ b/2
  have hb'b : b' ≤ b / 2 := bb_aux s l b l' s' b' hs hs4 hl hls hlb hl'2 hs'lo
    (by rwa [le_div_iff₀ hs'pos] at hb'le2) hb'pos.le
  -- theta
  have ht'pos : 0 < l' / l * (3 / 2) := by positivity
  have ht' : l' / l * (3 / 2) * b ^ 2 ≤ l' := by
    have : 3 / 2 * b ^ 2 ≤ l := th_aux s l b hs hs4 hl hls hb hbl'
    have : l' / l * (3 / 2) * b ^ 2 = l' / l * (3 / 2 * b ^ 2) := by ring
    rw [this]
    calc l' / l * (3 / 2 * b ^ 2) ≤ l' / l * l := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = l' := by field_simp
  exact ⟨hs'pos, by linarith, hl', hl'4, hb'pos, hb'le2, hb'ge, hb, hb'b, ht'pos, ht'⟩

end GRCex



namespace GRCex

structure St where
  za : ℝ
  zb : ℝ
  zbar : ℝ
  lam : ℝ
  th : ℝ

noncomputable def stepSt (s : St) : St :=
  let l' := GoldenRatioVI.egraalStep Fc (3 / 2) s.lam s.th 1 s.zb s.za
  let zbar' := (3 / 2 : ℝ)⁻¹ * ((3 / 2 - 1) * s.zb + s.zbar)
  { za := s.zb, zb := P (zbar' - l' * Fc s.zb) l', zbar := zbar', lam := l', th := l' / s.lam * (3 / 2) }

noncomputable def st : ℕ → St
  | 0 => ⟨-1 / 4, -1 / 4, -1 / 4, 1 / 10000, 1⟩
  | n + 1 => stepSt (st n)

noncomputable def zz (n : ℕ) : ℝ := (st n).za
noncomputable def zzb (n : ℕ) : ℝ := (st n).zbar
noncomputable def ll (n : ℕ) : ℝ := (st n).lam
noncomputable def tt (n : ℕ) : ℝ := (st n).th

theorem zb_eq (n : ℕ) : (st n).zb = zz (n + 1) := rfl

theorem ll_succ (n : ℕ) :
    ll (n + 1) = GoldenRatioVI.egraalStep Fc (3 / 2) (ll n) (tt n) 1 (zz (n + 1)) (zz n) := rfl
theorem zzb_succ (n : ℕ) : zzb (n + 1) = (3 / 2 : ℝ)⁻¹ * ((3 / 2 - 1) * zz (n + 1) + zzb n) := rfl
theorem zz_succ_succ (n : ℕ) :
    zz (n + 2) = P (zzb (n + 1) - ll (n + 1) * Fc (zz (n + 1))) (ll (n + 1)) := rfl
theorem tt_succ (n : ℕ) : tt (n + 1) = ll (n + 1) / ll n * (3 / 2) := rfl
theorem zz_ss (m : ℕ) :
    zz (m + 1 + 1) = P (zzb (m + 1) - ll (m + 1) * Fc (zz (m + 1))) (ll (m + 1)) := rfl
theorem zz0 : zz 0 = -1 / 4 := rfl
theorem zz1 : zz 1 = -1 / 4 := rfl
theorem zzb0 : zzb 0 = -1 / 4 := rfl
theorem ll0 : ll 0 = 1 / 10000 := rfl
theorem tt0 : tt 0 = 1 := rfl

attribute [irreducible] zz zzb ll tt

theorem step_le_mid (lp tp a b : ℝ) (hlp : 0 < lp) (htp : 0 < tp) (hab : Fc b ≠ Fc a) (hba : b ≠ a) :
    0 < GoldenRatioVI.egraalStep Fc (3 / 2) lp tp 1 b a ∧
    GoldenRatioVI.egraalStep Fc (3 / 2) lp tp 1 b a ≤
      3 / 2 * tp / (4 * lp) * ((b - a) ^ 2 / (Fc b - Fc a) ^ 2) := by
  unfold GoldenRatioVI.egraalStep
  rw [if_neg hab]
  have h1 : 0 < (b - a) ^ 2 := by have : b - a ≠ 0 := sub_ne_zero.mpr hba; positivity
  have h2 : 0 < (Fc b - Fc a) ^ 2 := by have : Fc b - Fc a ≠ 0 := sub_ne_zero.mpr hab; positivity
  have : ‖b - a‖ ^ 2 / ‖Fc b - Fc a‖ ^ 2 = (b - a) ^ 2 / (Fc b - Fc a) ^ 2 := by
    simp [Real.norm_eq_abs, sq_abs]
  rw [this]
  refine ⟨lt_min (lt_min (by positivity) (mul_pos (by positivity) (div_pos h1 h2))) one_pos, ?_⟩
  exact le_trans (min_le_left _ _) (min_le_right _ _)

theorem stage1 : ll 1 = 1 / 9000 ∧ zzb 1 = -1 / 4 ∧ tt 1 = 5 / 3 ∧ Fc (zz 1) = -14 := by
  have hl1 : ll 1 = 1 / 9000 := by
    rw [ll_succ, zz0, zz1, ll0, tt0]
    unfold GoldenRatioVI.egraalStep
    rw [if_pos rfl]; norm_num
  refine ⟨hl1, ?_, ?_, ?_⟩
  · rw [zzb_succ, zz1, zzb0]; norm_num
  · rw [tt_succ, hl1, ll0]; norm_num
  · rw [zz1]; unfold Fc; norm_num

theorem z2_eq : zz 2 = P (-1 / 4 + 14 / 9000) (1 / 9000) := by
  obtain ⟨hl1, hzb1, -, hFz1⟩ := stage1
  rw [zz_succ_succ, hzb1, hl1, hFz1]; norm_num

theorem z2_bounds : 0 < zz 2 ∧ zz 2 ≤ 1 / 1800 ∧ 1 / 9000 ≤ zz 2 := by
  have hw1 : (-1 / 4 + 14 / 9000 : ℝ) < 0 := by norm_num
  rw [z2_eq]
  refine ⟨(P_spec _ _ (by norm_num)).1, ?_, P_ge _ _ hw1 (by norm_num) (by norm_num)⟩
  calc P (-1 / 4 + 14 / 9000) (1 / 9000) ≤ (1 / 9000) / (-(-1 / 4 + 14 / 9000)) :=
        P_le _ _ hw1 (by norm_num)
    _ ≤ 1 / 1800 := by norm_num

theorem mid1_real (z : ℝ) (hz : 0 < z) (hzle : z ≤ 1 / 1800) :
    (z - -1 / 4) ^ 2 / (Fc z - -14) ^ 2 ≤ 4 * z ^ 4 / 4 := by
  have hq : 0 < z ^ 2 := by positivity
  have hnum : (z - -1 / 4) ^ 2 ≤ 1 / 4 := by nlinarith
  have hFz2 : Fc z - -14 = 16 - 1 / z ^ 2 := by unfold Fc; ring
  rw [hFz2]
  have h2 := pow_le_pow_left₀ hz.le hzle 2
  have hbig : 32 ≤ 1 / z ^ 2 := by
    rw [le_div_iff₀ hq]; norm_num at h2; nlinarith
  have hden : 1 / (2 * z ^ 2) ≤ 1 / z ^ 2 - 16 := by
    have : 1 / (2 * z ^ 2) = (1 / z ^ 2) / 2 := by field_simp
    rw [this]; linarith
  have hden2 : (1 / (2 * z ^ 2)) ^ 2 ≤ (16 - 1 / z ^ 2) ^ 2 := by
    have : (16 - 1 / z ^ 2) ^ 2 = (1 / z ^ 2 - 16) ^ 2 := by ring
    rw [this]; exact pow_le_pow_left₀ (by positivity) hden 2
  calc (z - -1 / 4) ^ 2 / (16 - 1 / z ^ 2) ^ 2 ≤ (1 / 4) / (1 / (2 * z ^ 2)) ^ 2 :=
        div_le_div₀ (by norm_num) hnum (by positivity) hden2
    _ = 4 * z ^ 4 / 4 := by field_simp; ring

theorem l2_bounds : 0 < ll 2 ∧ ll 2 ≤ 5625 * zz 2 ^ 4 := by
  obtain ⟨hl1, -, ht1, hFz1⟩ := stage1
  obtain ⟨hz2pos, hz2le, -⟩ := z2_bounds
  have hFne : Fc (zz 2) ≠ Fc (zz 1) := by
    rw [hFz1]; unfold Fc
    have h2 := pow_le_pow_left₀ hz2pos.le hz2le 2
    have : 1800 ^ 2 ≤ 1 / zz 2 ^ 2 := by
      rw [le_div_iff₀ (by positivity)]; norm_num at h2 ⊢; nlinarith
    intro h; nlinarith
  have hne : zz 2 ≠ zz 1 := by rw [zz1]; intro h; linarith
  obtain ⟨hl2pos, hl2le⟩ := step_le_mid (ll 1) (tt 1) (zz 1) (zz 2) (by rw [hl1]; norm_num)
    (by rw [ht1]; norm_num) hFne hne
  rw [← ll_succ] at hl2pos hl2le
  simp only [Nat.reduceAdd] at hl2pos hl2le
  refine ⟨hl2pos, ?_⟩
  have hmid := mid1_real (zz 2) hz2pos hz2le
  rw [hl1, ht1, hFz1, zz1] at hl2le
  have h := mul_le_mul_of_nonneg_left hmid (by norm_num : (0:ℝ) ≤ 3 / 2 * (5 / 3) / (4 * (1 / 9000)))
  have : 3 / 2 * (5 / 3) / (4 * (1 / 9000)) * (4 * zz 2 ^ 4 / 4) = 5625 * zz 2 ^ 4 := by ring
  linarith

theorem base_hl2s (z l s : ℝ) (hz : 0 < z) (hzle : z ≤ 1 / 1800) (hl : l ≤ 5625 * z ^ 4)
    (hslo : 1 / 7 ≤ s) : l ≤ s ^ 4 := by
  have hz2_4 : z ^ 4 ≤ (1 / 1800) ^ 4 := pow_le_pow_left₀ hz.le hzle 4
  have hs4 : (1 / 7 : ℝ) ^ 4 ≤ s ^ 4 := pow_le_pow_left₀ (by norm_num) hslo 4
  norm_num at hz2_4 hs4 ⊢; nlinarith

theorem base_push (z l s : ℝ) (hz : 0 < z) (hzle : z ≤ 1 / 1800) (hl : l ≤ 5625 * z ^ 4)
    (hslo : 1 / 7 ≤ s) : l / z ^ 2 ≤ s / 2 := by
  have hq : 0 < z ^ 2 := by positivity
  rw [div_le_iff₀ hq]
  have h2 : z ^ 2 ≤ (1 / 1800) ^ 2 := pow_le_pow_left₀ hz.le hzle 2
  have e : 5625 * z ^ 4 = (5625 * z ^ 2) * z ^ 2 := by ring
  have : 5625 * z ^ 2 ≤ s / 2 := by norm_num at h2; linarith
  have := mul_le_mul_of_nonneg_right this hq.le
  linarith

theorem base_half (z l : ℝ) (hz : 0 < z) (hzle : z ≤ 1 / 1800) (hl : l ≤ 5625 * z ^ 4) :
    14 * l ≤ z / 2 := by
  have h3 : z ^ 3 ≤ (1 / 1800) ^ 3 := pow_le_pow_left₀ hz.le hzle 3
  have e : 14 * (5625 * z ^ 4) = (78750 * z ^ 3) * z := by ring
  have h : 78750 * z ^ 3 ≤ 1 / 2 := by norm_num at h3 ⊢; linarith
  have := mul_le_mul_of_nonneg_right h hz.le
  linarith

theorem base_th (z l : ℝ) (hz : 0 < z) (hzle : z ≤ 5 * (1 / 9000)) (hl : 0 < l) :
    l / (1 / 9000) * (3 / 2) * z ^ 2 ≤ l := by
  have h2 : z ^ 2 ≤ (5 * (1 / 9000)) ^ 2 := pow_le_pow_left₀ hz.le hzle 2
  have e : l / (1 / 9000) * (3 / 2) * z ^ 2 = l * (13500 * z ^ 2) := by ring
  rw [e]
  have h : 13500 * z ^ 2 ≤ 1 := by norm_num at h2; linarith
  have := mul_le_mul_of_nonneg_left h hl.le
  linarith

theorem base_real (z l s b t : ℝ) (hz : 0 < z) (hzle : z ≤ 1 / 1800) (hzge : 1 / 9000 ≤ z)
    (hl : 0 < l) (hl4 : l ≤ 5625 * z ^ 4) (hs : s = (1 / 2 - z) / 3)
    (hb : b = P (-s - l * Fc z) l) (ht : t = l / (1 / 9000) * (3 / 2)) :
    Inv s l z b t := by
  have hslo : 1 / 7 ≤ s := by rw [hs]; linarith
  have hshi : s ≤ 1 / 4 := by rw [hs]; linarith
  have hspos : 0 < s := by linarith
  have hw2eq : -s - l * Fc z = -s - 2 * l + l / z ^ 2 := by unfold Fc; ring
  have hpush := base_push z l s hz hzle hl4 hslo
  have hlsmall : l ≤ 1 / 1000 := by
    have := base_half z l hz hzle hl4; linarith
  have hw2 : -s - l * Fc z ≤ -s / 2 := by rw [hw2eq]; linarith
  have hw2' : -s - l * Fc z < 0 := by linarith
  have hbpos : 0 < b := by rw [hb]; exact (P_spec _ _ hl).1
  have hble : b ≤ 2 * l / s := by
    rw [hb]
    calc P _ l ≤ l / (-(-s - l * Fc z)) := P_le _ _ hw2' hl
      _ ≤ l / (s / 2) := div_le_div_of_nonneg_left hl.le (by linarith) (by linarith)
      _ = 2 * l / s := by field_simp
  have hbge : l ≤ b := by
    rw [hb]
    refine P_ge _ _ hw2' hl ?_
    rw [hw2eq]
    have : 0 ≤ l / z ^ 2 := by positivity
    linarith
  have hbhalf : b ≤ z / 2 := by
    have e1 : b ≤ 14 * l := by
      calc b ≤ 2 * l / s := hble
        _ ≤ 2 * l / (1 / 7) := div_le_div_of_nonneg_left (by positivity) (by norm_num) hslo
        _ = 14 * l := by ring
    have := base_half z l hz hzle hl4
    linarith
  have htpos : 0 < t := by rw [ht]; positivity
  have htz : t * z ^ 2 ≤ l := by rw [ht]; exact base_th z l hz (by linarith) hl
  exact ⟨hspos, hshi, hl, base_hl2s z l s hz hzle hl4 hslo, hbpos, hble, hbge, hz, hbhalf, htpos, htz⟩

theorem base :
    Inv (-zzb 2) (ll 2) (zz 2) (zz 3) (tt 2) := by
  obtain ⟨hl1, hzb1, -, -⟩ := stage1
  obtain ⟨hz2pos, hz2le, hz2ge⟩ := z2_bounds
  obtain ⟨hl2pos, hl2le⟩ := l2_bounds
  refine base_real (zz 2) (ll 2) (-zzb 2) (zz 3) (tt 2) hz2pos hz2le hz2ge hl2pos hl2le ?_ ?_ ?_
  · rw [zzb_succ, hzb1]; ring
  · rw [zz_ss 1]; ring_nf
  · rw [tt_succ, hl1]

theorem inv_ge (m : ℕ) (hm : 2 ≤ m) : Inv (-zzb m) (ll m) (zz m) (zz (m + 1)) (tt m) := by
  induction m, hm using Nat.le_induction with
  | base => exact base
  | succ m hm ih =>
    obtain ⟨hs, hs4, hl, hls, hb, hbl, hlb, ha, hba, ht, hta⟩ := ih
    have hne : zz (m + 1) ≠ zz m := by intro h; linarith
    have hFne : Fc (zz (m + 1)) ≠ Fc (zz m) := by
      intro h; apply hne
      unfold Fc at h
      have h2 : zz (m + 1) ^ 2 = zz m ^ 2 := by
        have : 1 / zz (m + 1) ^ 2 = 1 / zz m ^ 2 := by linarith
        have h' := congrArg (fun x => 1 / x) this
        simpa using h'
      nlinarith
    obtain ⟨hlpos, hlle⟩ := step_le_mid (ll m) (tt m) (zz m) (zz (m + 1)) hl ht hFne hne
    rw [← ll_succ] at hlpos hlle
    have hS := step (-zzb m) (ll m) (zz m) (zz (m + 1)) (tt m) (ll (m + 1))
      ⟨hs, hs4, hl, hls, hb, hbl, hlb, ha, hba, ht, hta⟩ hlpos hlle
    have e1 : -zzb (m + 1) = (2 * -zzb m - zz (m + 1)) / 3 := by
      rw [zzb_succ]; ring
    have e1' : zzb (m + 1) = -((2 * -zzb m - zz (m + 1)) / 3) := by linarith
    have e3 : tt (m + 1) = ll (m + 1) / ll m * (3 / 2) := tt_succ _
    rw [e1, zz_ss, e1', e3]
    exact hS

theorem inv_all (n : ℕ) : Inv (-zzb (n + 2)) (ll (n + 2)) (zz (n + 2)) (zz (n + 2 + 1)) (tt (n + 2)) :=
  inv_ge (n + 2) (by omega)

theorem zzb_neg (n : ℕ) : zzb n < 0 := by
  match n with
  | 0 => rw [zzb0]; norm_num
  | 1 => rw [zzb_succ, zz1, zzb0]; norm_num
  | n + 2 => have := (inv_all n).1; linarith

end GRCex



namespace GRCex

theorem ll_pos (n : ℕ) : 0 < ll n := by
  match n with
  | 0 => rw [ll0]; norm_num
  | 1 => rw [stage1.1]; norm_num
  | n + 2 => exact (inv_all n).2.2.1

theorem hyp_cvx : GoldenRatioVI.IsProperConvexLsc (Set.Ioi (0:ℝ)) (fun x => -Real.log x) := by
  refine ⟨⟨1, Set.mem_Ioi.mpr one_pos⟩, strictConcaveOn_log_Ioi.concaveOn.neg, ?_⟩
  intro x y hy
  unfold GoldenRatioVI.extVal at hy ⊢
  by_cases hx : x ∈ Set.Ioi (0:ℝ)
  · rw [if_pos hx] at hy
    have hc : ContinuousAt (fun x' : ℝ => ((-Real.log x' : ℝ) : EReal)) x := by
      have : ContinuousAt (fun x' : ℝ => -Real.log x') x :=
        (Real.continuousAt_log (ne_of_gt hx)).neg
      exact continuous_coe_real_ereal.continuousAt.comp this
    have h1 := hc.eventually (lt_mem_nhds hy)
    have h2 : ∀ᶠ x' in 𝓝 x, x' ∈ Set.Ioi (0:ℝ) := Ioi_mem_nhds hx
    filter_upwards [h1, h2] with x' h1' h2'
    rw [if_pos h2']; exact h1'
  · rw [if_neg hx] at hy
    have hx0 : x ≤ 0 := not_lt.mp hx
    induction y using EReal.rec with
    | bot =>
      refine Eventually.of_forall (fun x' => ?_)
      dsimp only
      split_ifs
      · exact EReal.bot_lt_coe _
      · exact bot_lt_top
    | coe r =>
      have hmem : Set.Iio (Real.exp (-r)) ∈ 𝓝 x := Iio_mem_nhds (lt_of_le_of_lt hx0 (Real.exp_pos _))
      filter_upwards [hmem] with x' hx'
      split_ifs with h
      · have h' : (0:ℝ) < x' := h
        have : Real.log x' < -r := by
          rw [← Real.log_exp (-r)]; exact Real.log_lt_log h' hx'
        exact EReal.coe_lt_coe_iff.mpr (by linarith)
      · exact EReal.coe_lt_top r
    | top => exact absurd hy (lt_irrefl _)

theorem hyp_mono : GoldenRatioVI.IsMonotoneOn (Set.Ioi (0:ℝ)) Fc := by
  intro u hu v hv
  have hu' : (0:ℝ) < u := hu
  have hv' : (0:ℝ) < v := hv
  have e : inner ℝ (Fc u - Fc v) (u - v) = (u - v) * (Fc u - Fc v) := by simp
  rw [e, Fc_sub]
  have : (u - v) * (1 / v ^ 2 - 1 / u ^ 2) = (u - v) ^ 2 * (u + v) / (u ^ 2 * v ^ 2) := by
    field_simp; ring
  rw [this]; positivity

theorem hyp_sol : GoldenRatioVI.IsVISolution (Set.Ioi (0:ℝ)) (fun x => -Real.log x) Fc 1 := by
  refine ⟨show (0:ℝ) < 1 from one_pos, ?_⟩
  intro z hz
  have hz' : (0:ℝ) < z := hz
  have e : inner ℝ (Fc 1) (z - 1) = (z - 1) := by simp [Fc]; ring
  rw [e]
  simp only [Real.log_one, neg_zero]
  have := Real.log_le_sub_one_of_pos hz'
  linarith

theorem hyp_lip : LocallyLipschitzOn (Set.Ioi (0:ℝ)) Fc := by
  intro x hx
  have hx' : (0:ℝ) < x := hx
  have hcd : ContDiffAt ℝ 1 Fc x := by
    show ContDiffAt ℝ 1 (fun x => 2 - 1 / x ^ 2) x
    exact contDiffAt_const.sub (contDiffAt_const.div (contDiffAt_id.pow 2)
      (pow_ne_zero 2 (ne_of_gt hx')))
  obtain ⟨K, t, ht, hK⟩ := hcd.exists_lipschitzOnWith
  exact ⟨K, t, mem_nhdsWithin_of_mem_nhds ht, hK⟩

theorem hyp_gold : (3 / 2 : ℝ) ≤ Real.goldenRatio := by
  unfold Real.goldenRatio
  have : (2:ℝ) ≤ Real.sqrt 5 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  linarith

theorem hyp_run : GoldenRatioVI.IsEGRAALRun (Set.Ioi (0:ℝ)) (fun x => -Real.log x) Fc (3 / 2)
    (1 / 10000) 1 zz zzb ll tt := by
  refine ⟨by rw [zzb0, zz1], ll0, tt0, ?_⟩
  intro k hk
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  refine ⟨ll_succ j, ?_, ?_, tt_succ j⟩
  · rw [zzb_succ]; simp only [smul_eq_mul]
  · rw [zz_ss j]
    have hl := ll_pos (j + 1)
    refine ⟨(P_spec _ _ hl).1, ?_⟩
    intro x hx
    have hx' : (0:ℝ) < x := hx
    have h := P_min (zzb (j + 1) - ll (j + 1) * Fc (zz (j + 1))) (ll (j + 1)) x hl hx'
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
    exact h

end GRCex




namespace GRCex

theorem zz_pos2 (n : ℕ) : 0 < zz (n + 2) := (inv_all n).2.2.2.2.2.2.2.1

theorem zz_geom (n : ℕ) : zz (n + 2) ≤ (1 / 2) ^ n * zz 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h := (inv_all n).2.2.2.2.2.2.2.2.1
    have e : n + 1 + 2 = n + 2 + 1 := by omega
    rw [e, pow_succ]
    nlinarith

theorem ll_geom (n : ℕ) : ll (n + 2) ≤ (1 / 2) ^ (n + 1) * zz 2 := by
  have h := (inv_all n).2.2.2.2.2.2.1
  have g := zz_geom (n + 1)
  have e : n + 1 + 2 = n + 2 + 1 := by omega
  rw [e] at g
  linarith

theorem zz_tendsto : Tendsto zz atTop (𝓝 0) := by
  rw [← Filter.tendsto_add_atTop_iff_nat 2]
  have hg : Tendsto (fun n : ℕ => (1 / 2 : ℝ) ^ n * zz 2) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const (zz 2)
    simpa using this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hg
    (fun n => (zz_pos2 n).le) (fun n => zz_geom n)

theorem zz_abs (n : ℕ) : |zz n| ≤ 1 := by
  match n with
  | 0 => rw [zz0]; norm_num [abs_of_neg]
  | 1 => rw [zz1]; norm_num [abs_of_neg]
  | n + 2 =>
    rw [abs_of_pos (zz_pos2 n)]
    have h1 := zz_geom n
    have h2 := z2_bounds.2.1
    have h3 : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have h4 := z2_bounds.1
    nlinarith

theorem zz_bdd : Bornology.IsBounded (Set.range zz) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨1, ?_⟩
  rintro _ ⟨n, rfl⟩
  simpa [Real.dist_eq] using zz_abs n

end GRCex

theorem solution : ¬ (∀ {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {D : Set E} {g : E → ℝ} {F : E → E} {phi lam0 lbar : ℝ}
    {z zbar : ℕ → E} {lam theta : ℕ → ℝ},
    GoldenRatioVI.IsProperConvexLsc D g → GoldenRatioVI.IsMonotoneOn D F →
    (∃ zs, GoldenRatioVI.IsVISolution D g F zs) → LocallyLipschitzOn D F →
    1 < phi → phi ≤ Real.goldenRatio → 0 < lam0 → 0 < lbar →
    GoldenRatioVI.IsEGRAALRun D g F phi lam0 lbar z zbar lam theta →
    Bornology.IsBounded (Set.range z) →
    ∃ c C : ℝ, 0 < c ∧ ∀ k, c ≤ lam k ∧ lam k ≤ C ∧ c ≤ theta k ∧ theta k ≤ C) := by
  intro H
  obtain ⟨c, C, hc, hk⟩ := H (E := ℝ) (D := Set.Ioi 0) (g := fun x => -Real.log x)
    (F := GRCex.Fc) (phi := 3 / 2) (lam0 := 1 / 10000) (lbar := 1) (z := GRCex.zz)
    (zbar := GRCex.zzb) (lam := GRCex.ll) (theta := GRCex.tt)
    GRCex.hyp_cvx GRCex.hyp_mono ⟨1, GRCex.hyp_sol⟩ GRCex.hyp_lip (by norm_num) GRCex.hyp_gold
    (by norm_num) one_pos GRCex.hyp_run GRCex.zz_bdd
  have hz2 := GRCex.z2_bounds
  obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (show 0 < c / (GRCex.zz 2) from div_pos hc hz2.1)
    (by norm_num : (1 / 2 : ℝ) < 1)
  have h1 := (hk (n + 2)).1
  have h2 := GRCex.ll_geom n
  have h3 : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2) ^ n := pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  rw [lt_div_iff₀ hz2.1] at hn
  nlinarith [hz2.1]
