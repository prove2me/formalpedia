-- Prove2me | solution 1 for Figure8.figure_eight_convex_lobes
-- status  : ACCEPTED   (prove)
-- author  : @xuanji
-- created : 2026-12-12T16:02:35.239184+00:00
-- url     : https://prove2.me/submissions/5b1ea163-2e14-46ed-a23f-e760ae29687c

import Mathlib
import Definitions.hex_4a.hex_c4.Def_NBodyChoreography_Figure8
import Definitions.hex_7e.hex_89.Def_Fig8Shooting_Data
import Definitions.hex_a8.hex_19.Def_Fig8Shooting_Curv
import Theorems.hex_63.hex_52.Thm_Fig8C_cert_chunk_0
import Theorems.hex_a9.hex_66.Thm_Fig8C_cert_chunk_1
import Theorems.hex_30.hex_cf.Thm_Fig8C_cert_chunk_2
import Theorems.hex_a6.hex_34.Thm_Fig8C_cert_chunk_3
import Theorems.hex_87.hex_27.Thm_Fig8C_cert_chunk_4
import Theorems.hex_a9.hex_b9.Thm_Fig8C_cert_chunk_5
import Theorems.hex_2c.hex_13.Thm_Fig8C_cert_chunk_6
import Theorems.hex_9e.hex_82.Thm_Fig8C_cert_chunk_7
import Theorems.hex_fa.hex_e3.Thm_Fig8C_cert_chunk_8
import Theorems.hex_ea.hex_af.Thm_Fig8C_cert_chunk_9
import Theorems.hex_95.hex_00.Thm_Fig8C_cert_point_1
import Theorems.hex_cb.hex_02.Thm_Fig8C_cert_point_2
import Theorems.hex_9e.hex_26.Thm_Fig8C_cert_point_3
import Theorems.hex_2c.hex_38.Thm_Fig8C_cert_point_4
import Theorems.hex_0f.hex_85.Thm_Fig8C_curv_chunk_0
import Theorems.hex_2c.hex_87.Thm_Fig8C_curv_chunk_1
import Theorems.hex_67.hex_40.Thm_Fig8C_curv_chunk_2
import Theorems.hex_22.hex_ff.Thm_Fig8C_curv_chunk_3
import Theorems.hex_df.hex_e2.Thm_Fig8C_curv_chunk_4
import Theorems.hex_68.hex_99.Thm_Fig8C_curv_chunk_5
import Theorems.hex_8d.hex_96.Thm_Fig8C_curv_chunk_6
import Theorems.hex_94.hex_1b.Thm_Fig8C_curv_chunk_7
import Theorems.hex_71.hex_8e.Thm_Fig8C_curv_chunk_8
import Theorems.hex_6b.hex_f6.Thm_Fig8C_curv_chunk_9

open ComplexConjugate

-- ===== IV =====
namespace Fig8C

/-! ### semantics -/

noncomputable def toR (n : Int) : ℝ := (n : ℝ) / 2 ^ 80

def IV.mem (x : ℝ) (a : IV) : Prop := toR a.lo ≤ x ∧ x ≤ toR a.hi

lemma S_pos : (0 : ℝ) < 2 ^ 80 := by positivity
lemma S_cast : ((S : Int) : ℝ) = 2 ^ 80 := by norm_num [S]
lemma S2_cast : ((S2 : Int) : ℝ) = 2 ^ 80 * 2 ^ 80 := by norm_num [S2]

lemma toR_add (m n : Int) : toR (m + n) = toR m + toR n := by simp [toR, add_div]
lemma toR_sub (m n : Int) : toR (m - n) = toR m - toR n := by simp [toR, sub_div]
lemma toR_neg (n : Int) : toR (-n) = -toR n := by simp [toR, neg_div]
lemma toR_le {m n : Int} (h : m ≤ n) : toR m ≤ toR n := by
  unfold toR; gcongr
lemma toR_lt {m n : Int} (h : m < n) : toR m < toR n := by
  unfold toR; gcongr
lemma toR_nonneg {n : Int} (h : 0 ≤ n) : 0 ≤ toR n := by
  have := toR_le h; simpa [toR] using this
lemma toR_nonpos {n : Int} (h : n ≤ 0) : toR n ≤ 0 := by
  have := toR_le h; simpa [toR] using this
lemma toR_pos {n : Int} (h : 0 < n) : 0 < toR n := by
  have := toR_lt h; simpa [toR] using this

lemma fdiv_le (p : Int) : toR (fdiv p) ≤ (p : ℝ) / (2 ^ 80 * 2 ^ 80) := by
  unfold toR fdiv
  have hS : (0 : Int) < S := by simp [S]
  have h := Int.ediv_mul_le p hS.ne'
  have h' : ((p / S : Int) : ℝ) * (2 ^ 80) ≤ p := by
    rw [← S_cast]; exact_mod_cast h
  rw [div_le_div_iff₀ S_pos (by positivity)]
  nlinarith [S_pos]

lemma le_cdiv (p : Int) : (p : ℝ) / (2 ^ 80 * 2 ^ 80) ≤ toR (cdiv p) := by
  have := fdiv_le (-p)
  unfold toR cdiv at *
  unfold fdiv at this
  push_cast at *
  linarith

lemma IV.add_mem {x y : ℝ} {a b : IV} (hx : IV.mem x a) (hy : IV.mem y b) :
    IV.mem (x + y) (a.add b) := by
  unfold IV.mem IV.add at *; simp only [toR_add]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma IV.sub_mem {x y : ℝ} {a b : IV} (hx : IV.mem x a) (hy : IV.mem y b) :
    IV.mem (x - y) (a.sub b) := by
  unfold IV.mem IV.sub at *; simp only [toR_sub]; constructor <;> linarith [hx.1, hx.2, hy.1, hy.2]

lemma IV.neg_mem {x : ℝ} {a : IV} (hx : IV.mem x a) : IV.mem (-x) a.neg := by
  unfold IV.mem IV.neg at *; simp only [toR_neg]; constructor <;> linarith [hx.1, hx.2]

lemma mul_bounds {x y a b c d : ℝ} (hx : a ≤ x ∧ x ≤ b) (hy : c ≤ y ∧ y ≤ d) :
    min (min (a * c) (a * d)) (min (b * c) (b * d)) ≤ x * y ∧
      x * y ≤ max (max (a * c) (a * d)) (max (b * c) (b * d)) := by
  obtain ⟨h1, h2⟩ := hx; obtain ⟨h3, h4⟩ := hy
  constructor
  · rcases le_total 0 y with hy0 | hy0
    · have : a * y ≤ x * y := by nlinarith
      rcases le_total 0 a with ha | ha
      · have : a * c ≤ a * y := by nlinarith
        simp only [min_le_iff]; left; left; linarith
      · have : a * d ≤ a * y := by nlinarith
        simp only [min_le_iff]; left; right; linarith
    · have : b * y ≤ x * y := by nlinarith
      rcases le_total 0 b with hb | hb
      · have : b * c ≤ b * y := by nlinarith
        simp only [min_le_iff]; right; left; linarith
      · have : b * d ≤ b * y := by nlinarith
        simp only [min_le_iff]; right; right; linarith
  · rcases le_total 0 y with hy0 | hy0
    · have : x * y ≤ b * y := by nlinarith
      rcases le_total 0 b with hb | hb
      · have : b * y ≤ b * d := by nlinarith
        simp only [le_max_iff]; right; right; linarith
      · have : b * y ≤ b * c := by nlinarith
        simp only [le_max_iff]; right; left; linarith
    · have : x * y ≤ a * y := by nlinarith
      rcases le_total 0 a with ha | ha
      · have : a * y ≤ a * d := by nlinarith
        simp only [le_max_iff]; left; right; linarith
      · have : a * y ≤ a * c := by nlinarith
        simp only [le_max_iff]; left; left; linarith

lemma toR_mul_toR (m n : Int) : toR m * toR n = ((m * n : Int) : ℝ) / (2 ^ 80 * 2 ^ 80) := by
  unfold toR; push_cast; field_simp

lemma cast_min4 (a b c d : Int) : ((min4 a b c d : Int) : ℝ) =
    min (min (a : ℝ) b) (min (c : ℝ) d) := by simp only [min4, Int.cast_min]
lemma cast_max4 (a b c d : Int) : ((max4 a b c d : Int) : ℝ) =
    max (max (a : ℝ) b) (max (c : ℝ) d) := by simp only [max4, Int.cast_max]

lemma IV.mul_mem {x y : ℝ} {a b : IV} (hx : IV.mem x a) (hy : IV.mem y b) :
    IV.mem (x * y) (a.mul b) := by
  have hb := mul_bounds hx hy
  simp only [toR_mul_toR] at hb
  have hD : (0 : ℝ) < 2 ^ 80 * 2 ^ 80 := by positivity
  constructor
  · refine (fdiv_le _).trans ?_
    rw [cast_min4, div_le_iff₀ hD]
    have := hb.1
    simp only [min_le_iff] at this ⊢
    rcases this with (h | h) | (h | h) <;> [left; left; right; right] <;>
      [left; right; left; right] <;> rwa [div_le_iff₀ hD] at h
  · refine le_trans ?_ (le_cdiv _)
    rw [cast_max4, le_div_iff₀ hD]
    have := hb.2
    simp only [le_max_iff] at this ⊢
    rcases this with (h | h) | (h | h) <;> [left; left; right; right] <;>
      [left; right; left; right] <;> rwa [le_div_iff₀ hD] at h

lemma IV.sq_mem {x : ℝ} {a : IV} (hx : IV.mem x a) : IV.mem (x ^ 2) a.sq := by
  have hD : (0 : ℝ) < 2 ^ 80 * 2 ^ 80 := by positivity
  obtain ⟨h1, h2⟩ := hx
  unfold IV.sq
  split_ifs with ha hb
  · have h0 : 0 ≤ toR a.lo := toR_nonneg ha
    constructor
    · refine (fdiv_le _).trans ?_
      rw [← toR_mul_toR]; nlinarith
    · refine le_trans ?_ (le_cdiv _)
      rw [← toR_mul_toR]; nlinarith
  · have h0 : toR a.hi ≤ 0 := toR_nonpos hb
    constructor
    · refine (fdiv_le _).trans ?_
      rw [← toR_mul_toR]; nlinarith
    · refine le_trans ?_ (le_cdiv _)
      rw [← toR_mul_toR]; nlinarith
  · constructor
    · simp [toR]; positivity
    · refine le_trans ?_ (le_cdiv _)
      push_cast
      rw [← max_div_div_right hD.le]
      have e1 : (a.lo : ℝ) * a.lo / (2 ^ 80 * 2 ^ 80) = toR a.lo * toR a.lo := by
        unfold toR; ring
      have e2 : (a.hi : ℝ) * a.hi / (2 ^ 80 * 2 ^ 80) = toR a.hi * toR a.hi := by
        unfold toR; ring
      rw [e1, e2]
      rcases le_total 0 x with h | h
      · exact le_max_of_le_right (by nlinarith)
      · exact le_max_of_le_left (by nlinarith)

lemma IV.inv_mem {x : ℝ} {a : IV} (hx : IV.mem x a) (hpos : 0 < a.lo) :
    IV.mem x⁻¹ a.inv := by
  obtain ⟨h1, h2⟩ := hx
  have hlo : 0 < toR a.lo := toR_pos hpos
  have hxp : 0 < x := lt_of_lt_of_le hlo h1
  have hhi : 0 < a.hi := by
    by_contra hc; push Not at hc
    linarith [toR_nonpos hc]
  have hhiR : (0:ℝ) < a.hi := by exact_mod_cast hhi
  have hloR : (0:ℝ) < a.lo := by exact_mod_cast hpos
  have hD : (0 : ℝ) < 2 ^ 80 * 2 ^ 80 := by positivity
  unfold IV.inv IV.mem toR at *
  rw [div_le_iff₀ S_pos] at h1
  rw [le_div_iff₀ S_pos] at h2
  have hy : x * x⁻¹ = 1 := mul_inv_cancel₀ hxp.ne'
  have hyp : 0 < x⁻¹ := inv_pos.mpr hxp
  constructor
  · have e := Int.ediv_mul_le S2 hhi.ne'
    have e' : ((S2 / a.hi : Int) : ℝ) * a.hi ≤ 2 ^ 80 * 2 ^ 80 := by
      rw [← S2_cast]; exact_mod_cast e
    show ((S2 / a.hi : Int) : ℝ) / 2 ^ 80 ≤ x⁻¹
    rw [div_le_iff₀ S_pos]
    set q : ℝ := ((S2 / a.hi : Int) : ℝ)
    rcases le_or_gt q 0 with hq | hq
    · nlinarith
    · have h3 : q * x * 2 ^ 80 ≤ 2 ^ 80 * 2 ^ 80 := by nlinarith
      have h4 : q * x ≤ 2 ^ 80 := by nlinarith
      calc q = q * x * x⁻¹ := by rw [mul_assoc, hy, mul_one]
        _ ≤ 2 ^ 80 * x⁻¹ := by gcongr
        _ = x⁻¹ * 2 ^ 80 := by ring
  · have e := Int.ediv_mul_le (-S2) hpos.ne'
    have e' : (((-S2) / a.lo : Int) : ℝ) * a.lo ≤ -(2 ^ 80 * 2 ^ 80) := by
      rw [← S2_cast]; exact_mod_cast e
    show x⁻¹ ≤ ((-((-S2) / a.lo) : Int) : ℝ) / 2 ^ 80
    rw [le_div_iff₀ S_pos]
    push_cast
    set r : ℝ := (((-S2) / a.lo : Int) : ℝ)
    have hr : 0 < -r := by nlinarith
    have h3 : 2 ^ 80 * 2 ^ 80 ≤ -r * (x * 2 ^ 80) := by nlinarith
    have h4 : 2 ^ 80 ≤ -r * x := by nlinarith
    calc x⁻¹ * 2 ^ 80 ≤ x⁻¹ * (-r * x) := by gcongr
      _ = -r := by rw [mul_comm (-r), ← mul_assoc, mul_comm x⁻¹, hy, one_mul]

lemma sqLo_sq (n : Nat) : sqLo n * sqLo n ≤ n := by
  unfold sqLo; split_ifs with h
  · exact h
  · simp

lemma le_sqHi_sq (n : Nat) : n ≤ sqHi n * sqHi n := by
  unfold sqHi; split_ifs with h
  · exact h
  · nlinarith

lemma toNat_cast_ge (a : Int) : (a : ℝ) ≤ ((a.toNat : ℕ) : ℝ) := by
  have : a ≤ (a.toNat : Int) := Int.self_le_toNat a
  exact_mod_cast this

lemma toNat_cast_le {a : Int} (h : 0 ≤ a) : ((a.toNat : ℕ) : ℝ) = a := by
  have : ((a.toNat : ℕ) : Int) = a := Int.toNat_of_nonneg h
  exact_mod_cast this

lemma S_toNat : ((S.toNat : ℕ) : ℝ) = 2 ^ 80 := by
  rw [toNat_cast_le (by norm_num [S])]; exact S_cast

lemma IV.sqrt_mem {x : ℝ} {a : IV} (hx : IV.mem x a) (h0 : 0 ≤ x) :
    IV.mem (Real.sqrt x) a.sqrt := by
  obtain ⟨h1, h2⟩ := hx
  unfold IV.sqrt IV.mem toR
  simp only [Int.cast_natCast]
  constructor
  · set r := sqLo (a.lo.toNat * S.toNat)
    have hr : ((r * r : ℕ) : ℝ) ≤ ((a.lo.toNat * S.toNat : ℕ) : ℝ) := by exact_mod_cast sqLo_sq _
    push_cast at hr
    rw [S_toNat] at hr
    apply Real.le_sqrt_of_sq_le
    rw [div_pow]
    rw [div_le_iff₀ (by positivity)]
    rcases le_total 0 a.lo with hl | hl
    · rw [toNat_cast_le hl] at hr
      have : (a.lo : ℝ) ≤ x * 2 ^ 80 := by unfold toR at h1; rwa [div_le_iff₀ S_pos] at h1
      nlinarith
    · have : a.lo.toNat = 0 := Int.toNat_of_nonpos hl
      rw [this] at hr; simp at hr
      nlinarith
  · set r := sqHi (a.hi.toNat * S.toNat)
    have hr : ((a.hi.toNat * S.toNat : ℕ) : ℝ) ≤ ((r * r : ℕ) : ℝ) := by exact_mod_cast le_sqHi_sq _
    push_cast at hr
    rw [S_toNat] at hr
    rw [Real.sqrt_le_iff]
    refine ⟨by positivity, ?_⟩
    have hx2 : x * 2 ^ 80 ≤ a.hi := by unfold toR at h2; rwa [le_div_iff₀ S_pos] at h2
    have := toNat_cast_ge a.hi
    rw [div_pow, le_div_iff₀ (by positivity)]
    nlinarith

lemma IV.hull_left {x : ℝ} {a b : IV} (hx : IV.mem x a) : IV.mem x (a.hull b) := by
  unfold IV.hull IV.mem at *
  exact ⟨(toR_le (min_le_left _ _)).trans hx.1, hx.2.trans (toR_le (le_max_left _ _))⟩

lemma IV.hull_right {x : ℝ} {a b : IV} (hx : IV.mem x b) : IV.mem x (a.hull b) := by
  unfold IV.hull IV.mem at *
  exact ⟨(toR_le (min_le_right _ _)).trans hx.1, hx.2.trans (toR_le (le_max_right _ _))⟩

lemma IV.infl_mem {x : ℝ} {a : IV} {e : Int} (he : 0 ≤ e) (hx : IV.mem x a) :
    IV.mem x (a.infl e) := by
  unfold IV.infl IV.mem at *
  exact ⟨(toR_le (show a.lo - e ≤ a.lo by omega)).trans hx.1, hx.2.trans (toR_le (show a.hi ≤ a.hi + e by omega))⟩

/-- strict membership -/
def IV.smem (x : ℝ) (a : IV) : Prop := toR a.lo < x ∧ x < toR a.hi

lemma IV.smem_of_inside {x : ℝ} {a b : IV} (h : a.inside b = true) (hx : IV.mem x a) :
    IV.smem x b := by
  unfold IV.inside at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨(toR_lt h.1).trans_le hx.1, hx.2.trans_lt (toR_lt h.2)⟩

lemma IV.mem_of_smem {x : ℝ} {a : IV} (h : IV.smem x a) : IV.mem x a := ⟨h.1.le, h.2.le⟩

end Fig8C

-- ===== Calc =====

open Set

namespace Fig8C


lemma first_exit' {X : Type*} [TopologicalSpace X] {γ : ℝ → X} {U : Set X} (hU : IsOpen U)
    {h : ℝ} (hc : ContinuousOn γ (Icc 0 h)) (h0 : γ 0 ∈ U)
    (hstep : ∀ s ∈ Ioc 0 h, (∀ r ∈ Ioo 0 s, γ r ∈ U) → γ s ∈ U) :
    ∀ s ∈ Icc 0 h, γ s ∈ U := by
  by_contra hne
  push Not at hne
  set K := Icc 0 h ∩ γ ⁻¹' Uᶜ
  have hK : IsCompact K :=
    isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc hU.isClosed_compl) inter_subset_left
  obtain ⟨s, hs⟩ := hne
  have hKne : K.Nonempty := ⟨s, hs.1, hs.2⟩
  obtain ⟨m, hm, hmin⟩ := hK.exists_isLeast hKne
  obtain ⟨⟨hm0, hmh⟩, hmU⟩ := hm
  have hm0' : 0 < m := by
    rcases hm0.lt_or_eq with h' | h'
    · exact h'
    · subst h'; exact absurd h0 hmU
  apply hmU
  refine hstep m ⟨hm0', hmh⟩ fun r hr => ?_
  by_contra hrU
  have : m ≤ r := hmin ⟨⟨hr.1.le, hr.2.le.trans hmh⟩, hrU⟩
  linarith [hr.2]

lemma mvt1 {f f1 : ℝ → ℝ} {h : ℝ} (hh : 0 < h) (d0 : ∀ s ∈ Icc 0 h, HasDerivAt f (f1 s) s) :
    ∃ c ∈ Ioo 0 h, f h = f 0 + h * f1 c := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f f1 hh
    (fun s hs => (d0 s hs).continuousAt.continuousWithinAt)
    (fun s hs => d0 s (Ioo_subset_Icc_self hs))
  refine ⟨c, hc, ?_⟩
  rw [he, sub_zero]; field_simp; ring

lemma taylor1_le {f f1 : ℝ → ℝ} {h K : ℝ} (hh : 0 ≤ h) (d0 : ∀ s ∈ Icc 0 h, HasDerivAt f (f1 s) s)
    (hK : ∀ s ∈ Ioo 0 h, f1 s ≤ K) : f h ≤ f 0 + h * K := by
  rcases hh.lt_or_eq with hh | hh
  · obtain ⟨c, hc, he⟩ := mvt1 hh d0
    rw [he]; have := hK c hc; nlinarith
  · subst hh; simp

lemma taylor2_le {f f1 f2 : ℝ → ℝ} {h K : ℝ} (hh : 0 ≤ h)
    (d0 : ∀ s ∈ Icc 0 h, HasDerivAt f (f1 s) s) (d1 : ∀ s ∈ Icc 0 h, HasDerivAt f1 (f2 s) s)
    (hK : ∀ s ∈ Ioo 0 h, f2 s ≤ K) : f h ≤ f 0 + h * f1 0 + h ^ 2 / 2 * K := by
  set ψ := fun s => f s - s * f1 0 - s ^ 2 / 2 * K
  have dψ : ∀ s ∈ Icc 0 h, HasDerivAt ψ (f1 s - f1 0 - s * K) s := by
    intro s hs
    exact (((d0 s hs).sub ((hasDerivAt_id' s).mul_const (f1 0))).sub
      (((hasDerivAt_pow 2 s).div_const 2).mul_const K)).congr_deriv (by norm_num)
  have hb : ∀ s ∈ Ioo 0 h, f1 s - f1 0 - s * K ≤ 0 := by
    intro s hs
    have := taylor1_le (f := f1) (f1 := f2) (K := K) hs.1.le
      (fun r hr => d1 r ⟨hr.1, hr.2.trans hs.2.le⟩) (fun r hr => hK r ⟨hr.1, hr.2.trans hs.2⟩)
    linarith
  have := taylor1_le hh dψ hb
  simp only [ψ] at this; simp at this; linarith

lemma taylor3_le {f f1 f2 f3 : ℝ → ℝ} {h K : ℝ} (hh : 0 ≤ h)
    (d0 : ∀ s ∈ Icc 0 h, HasDerivAt f (f1 s) s) (d1 : ∀ s ∈ Icc 0 h, HasDerivAt f1 (f2 s) s)
    (d2 : ∀ s ∈ Icc 0 h, HasDerivAt f2 (f3 s) s)
    (hK : ∀ s ∈ Ioo 0 h, f3 s ≤ K) :
    f h ≤ f 0 + h * f1 0 + h ^ 2 / 2 * f2 0 + h ^ 3 / 6 * K := by
  set ψ := fun s => f s - s * f1 0 - s ^ 2 / 2 * f2 0 - s ^ 3 / 6 * K
  have dψ : ∀ s ∈ Icc 0 h, HasDerivAt ψ (f1 s - f1 0 - s * f2 0 - s ^ 2 / 2 * K) s := by
    intro s hs
    exact ((((d0 s hs).sub ((hasDerivAt_id' s).mul_const (f1 0))).sub
      (((hasDerivAt_pow 2 s).div_const 2).mul_const (f2 0))).sub
      (((hasDerivAt_pow 3 s).div_const 6).mul_const K)).congr_deriv (by ring_nf)
  have hb : ∀ s ∈ Ioo 0 h, f1 s - f1 0 - s * f2 0 - s ^ 2 / 2 * K ≤ 0 := by
    intro s hs
    have := taylor2_le (f := f1) (f1 := f2) (f2 := f3) (K := K) hs.1.le
      (fun r hr => d1 r ⟨hr.1, hr.2.trans hs.2.le⟩) (fun r hr => d2 r ⟨hr.1, hr.2.trans hs.2.le⟩)
      (fun r hr => hK r ⟨hr.1, hr.2.trans hs.2⟩)
    linarith
  have := taylor1_le hh dψ hb
  simp only [ψ] at this; simp at this; linarith

/-- negate a derivative statement -/
lemma neg_derivs {f f1 : ℝ → ℝ} {h : ℝ} (d : ∀ s ∈ Icc 0 h, HasDerivAt f (f1 s) s) :
    ∀ s ∈ Icc 0 h, HasDerivAt (fun s => -f s) ((fun s => -f1 s) s) s :=
  fun s hs => (d s hs).neg

/-- second-order Taylor with interval remainder -/
lemma taylor2_mem {f f1 f2 : ℝ → ℝ} {h : ℝ} {J : IV} (hh : 0 < h)
    (d0 : ∀ s ∈ Icc 0 h, HasDerivAt f (f1 s) s) (d1 : ∀ s ∈ Icc 0 h, HasDerivAt f1 (f2 s) s)
    (hJ : ∀ s ∈ Ioo 0 h, IV.mem (f2 s) J) :
    ∃ c, IV.mem c J ∧ f h = f 0 + h * f1 0 + h ^ 2 / 2 * c := by
  have hu := taylor2_le hh.le d0 d1 (K := toR J.hi) fun s hs => (hJ s hs).2
  have hl := taylor2_le hh.le (neg_derivs d0) (neg_derivs d1) (K := -toR J.lo)
    fun s hs => by have := (hJ s hs).1; simp; linarith
  have hp : 0 < h ^ 2 / 2 := by positivity
  refine ⟨(f h - f 0 - h * f1 0) / (h ^ 2 / 2), ⟨?_, ?_⟩, by field_simp; ring⟩
  · rw [le_div_iff₀ hp]; simp at hl; nlinarith
  · rw [div_le_iff₀ hp]; nlinarith

lemma taylor3_mem {f f1 f2 f3 : ℝ → ℝ} {h : ℝ} {J : IV} (hh : 0 < h)
    (d0 : ∀ s ∈ Icc 0 h, HasDerivAt f (f1 s) s) (d1 : ∀ s ∈ Icc 0 h, HasDerivAt f1 (f2 s) s)
    (d2 : ∀ s ∈ Icc 0 h, HasDerivAt f2 (f3 s) s)
    (hJ : ∀ s ∈ Ioo 0 h, IV.mem (f3 s) J) :
    ∃ c, IV.mem c J ∧ f h = f 0 + h * f1 0 + h ^ 2 / 2 * f2 0 + h ^ 3 / 6 * c := by
  have hu := taylor3_le hh.le d0 d1 d2 (K := toR J.hi) fun s hs => (hJ s hs).2
  have hl := taylor3_le hh.le (neg_derivs d0) (neg_derivs d1) (neg_derivs d2) (K := -toR J.lo)
    fun s hs => by have := (hJ s hs).1; simp; linarith
  have hp : 0 < h ^ 3 / 6 := by positivity
  refine ⟨(f h - f 0 - h * f1 0 - h ^ 2 / 2 * f2 0) / (h ^ 3 / 6), ⟨?_, ?_⟩, by field_simp; ring⟩
  · rw [le_div_iff₀ hp]; simp at hl; nlinarith
  · rw [div_le_iff₀ hp]; nlinarith

end Fig8C

-- ===== RowS =====

open Set

namespace Fig8C

/-! ### rows of interval matrices acting on a parameter difference `w` -/

def Row.mem (x : ℝ) (R : Row) (w : Fin 4 → ℝ) : Prop :=
  ∃ m0 m1 m2 m3 : ℝ, IV.mem m0 R.c0 ∧ IV.mem m1 R.c1 ∧ IV.mem m2 R.c2 ∧ IV.mem m3 R.c3 ∧
    x = m0 * w 0 + m1 * w 1 + m2 * w 2 + m3 * w 3

section
variable {w : Fin 4 → ℝ}

lemma Row.add_mem {x y : ℝ} {a b : Row} (hx : Row.mem x a w) (hy : Row.mem y b w) :
    Row.mem (x + y) (a.add b) w := by
  obtain ⟨m0, m1, m2, m3, h0, h1, h2, h3, rfl⟩ := hx
  obtain ⟨n0, n1, n2, n3, k0, k1, k2, k3, rfl⟩ := hy
  exact ⟨m0 + n0, m1 + n1, m2 + n2, m3 + n3, IV.add_mem h0 k0, IV.add_mem h1 k1, IV.add_mem h2 k2,
    IV.add_mem h3 k3, by ring⟩

lemma Row.sub_mem {x y : ℝ} {a b : Row} (hx : Row.mem x a w) (hy : Row.mem y b w) :
    Row.mem (x - y) (a.sub b) w := by
  obtain ⟨m0, m1, m2, m3, h0, h1, h2, h3, rfl⟩ := hx
  obtain ⟨n0, n1, n2, n3, k0, k1, k2, k3, rfl⟩ := hy
  exact ⟨m0 - n0, m1 - n1, m2 - n2, m3 - n3, IV.sub_mem h0 k0, IV.sub_mem h1 k1, IV.sub_mem h2 k2,
    IV.sub_mem h3 k3, by ring⟩

lemma Row.neg_mem {x : ℝ} {a : Row} (hx : Row.mem x a w) : Row.mem (-x) a.neg w := by
  obtain ⟨m0, m1, m2, m3, h0, h1, h2, h3, rfl⟩ := hx
  exact ⟨-m0, -m1, -m2, -m3, IV.neg_mem h0, IV.neg_mem h1, IV.neg_mem h2, IV.neg_mem h3, by ring⟩

lemma Row.smul_mem {c x : ℝ} {C : IV} {a : Row} (hc : IV.mem c C) (hx : Row.mem x a w) :
    Row.mem (c * x) (a.smul C) w := by
  obtain ⟨m0, m1, m2, m3, h0, h1, h2, h3, rfl⟩ := hx
  exact ⟨c * m0, c * m1, c * m2, c * m3, IV.mul_mem hc h0, IV.mul_mem hc h1, IV.mul_mem hc h2,
    IV.mul_mem hc h3, by ring⟩

/-- real lower / upper bounds of `a * w` -/
noncomputable def lb (a : IV) (v : ℝ) : ℝ := min (toR a.lo * v) (toR a.hi * v)
noncomputable def ub (a : IV) (v : ℝ) : ℝ := max (toR a.lo * v) (toR a.hi * v)
noncomputable def Lb (R : Row) (w : Fin 4 → ℝ) : ℝ :=
  lb R.c0 (w 0) + lb R.c1 (w 1) + lb R.c2 (w 2) + lb R.c3 (w 3)
noncomputable def Ub (R : Row) (w : Fin 4 → ℝ) : ℝ :=
  ub R.c0 (w 0) + ub R.c1 (w 1) + ub R.c2 (w 2) + ub R.c3 (w 3)

lemma lb_le {m v : ℝ} {a : IV} (hm : IV.mem m a) : lb a v ≤ m * v := by
  unfold lb; rcases le_total 0 v with h | h
  · exact min_le_of_left_le (mul_le_mul_of_nonneg_right hm.1 h)
  · exact min_le_of_right_le (mul_le_mul_of_nonpos_right hm.2 h)

lemma le_ub {m v : ℝ} {a : IV} (hm : IV.mem m a) : m * v ≤ ub a v := by
  unfold ub; rcases le_total 0 v with h | h
  · exact le_max_of_le_right (mul_le_mul_of_nonneg_right hm.2 h)
  · exact le_max_of_le_left (mul_le_mul_of_nonpos_right hm.1 h)

lemma lb_lt {m v : ℝ} {a : IV} (hm : IV.smem m a) (hv : v ≠ 0) : lb a v < m * v := by
  unfold lb; rcases lt_or_gt_of_ne hv with h | h
  · exact min_lt_of_right_lt (mul_lt_mul_of_neg_right hm.2 h)
  · exact min_lt_of_left_lt (mul_lt_mul_of_pos_right hm.1 h)

lemma lt_ub {m v : ℝ} {a : IV} (hm : IV.smem m a) (hv : v ≠ 0) : m * v < ub a v := by
  unfold ub; rcases lt_or_gt_of_ne hv with h | h
  · exact lt_max_of_lt_left (mul_lt_mul_of_neg_right hm.1 h)
  · exact lt_max_of_lt_right (mul_lt_mul_of_pos_right hm.2 h)

lemma Row.bounds {x : ℝ} {R : Row} (hx : Row.mem x R w) : Lb R w ≤ x ∧ x ≤ Ub R w := by
  obtain ⟨m0, m1, m2, m3, h0, h1, h2, h3, rfl⟩ := hx
  unfold Lb Ub
  constructor
  · linarith [lb_le (v := w 0) h0, lb_le (v := w 1) h1, lb_le (v := w 2) h2, lb_le (v := w 3) h3]
  · linarith [le_ub (v := w 0) h0, le_ub (v := w 1) h1, le_ub (v := w 2) h2, le_ub (v := w 3) h3]

/-- endpoints realizing `lb`, `ub` -/
noncomputable def eL (a : IV) (v : ℝ) : ℝ := if toR a.lo * v ≤ toR a.hi * v then toR a.lo else toR a.hi
noncomputable def eU (a : IV) (v : ℝ) : ℝ := if toR a.lo * v ≤ toR a.hi * v then toR a.hi else toR a.lo

lemma eL_spec (a : IV) (v : ℝ) : eL a v * v = lb a v := by
  unfold eL lb; split_ifs with h
  · exact (min_eq_left h).symm
  · exact (min_eq_right (le_of_lt (not_le.mp h))).symm
lemma eU_spec (a : IV) (v : ℝ) : eU a v * v = ub a v := by
  unfold eU ub; split_ifs with h
  · exact (max_eq_right h).symm
  · exact (max_eq_left (le_of_lt (not_le.mp h))).symm

lemma conv_mem {a : IV} (hne : toR a.lo ≤ toR a.hi) (v l : ℝ) (hl : 0 ≤ l) (hl1 : l ≤ 1) :
    IV.mem (eL a v + l * (eU a v - eL a v)) a := by
  unfold eL eU; split_ifs <;> constructor <;> nlinarith

lemma Row.mem_of_bounds {x y : ℝ} {R : Row} (hy : Row.mem y R w) (h1 : Lb R w ≤ x)
    (h2 : x ≤ Ub R w) : Row.mem x R w := by
  obtain ⟨m0, m1, m2, m3, h0, h1', h2', h3, -⟩ := hy
  have n0 : toR R.c0.lo ≤ toR R.c0.hi := h0.1.trans h0.2
  have n1 : toR R.c1.lo ≤ toR R.c1.hi := h1'.1.trans h1'.2
  have n2 : toR R.c2.lo ≤ toR R.c2.hi := h2'.1.trans h2'.2
  have n3 : toR R.c3.lo ≤ toR R.c3.hi := h3.1.trans h3.2
  set l := (x - Lb R w) / (Ub R w - Lb R w)
  have hl0 : 0 ≤ l := div_nonneg (by linarith) (by linarith)
  have hl1 : l ≤ 1 := by
    rcases (sub_nonneg.mpr (h1.trans h2)).lt_or_eq with h | h
    · rw [div_le_one h]; linarith
    · simp [l, ← h]
  refine ⟨_, _, _, _, conv_mem n0 (w 0) l hl0 hl1, conv_mem n1 (w 1) l hl0 hl1,
    conv_mem n2 (w 2) l hl0 hl1, conv_mem n3 (w 3) l hl0 hl1, ?_⟩
  have e : ∀ (a : IV) (v : ℝ), (eL a v + l * (eU a v - eL a v)) * v = lb a v + l * (ub a v - lb a v) :=
    fun a v => by rw [← eL_spec, ← eU_spec]; ring
  rw [e, e, e, e]
  have key : x = Lb R w + l * (Ub R w - Lb R w) := by
    rcases (sub_nonneg.mpr (h1.trans h2)).lt_or_eq with h | h
    · simp only [l]; field_simp; ring
    · have : x = Lb R w := by linarith
      rw [this, ← h]; ring
  rw [key]; unfold Lb Ub; ring

def Row.smem (x : ℝ) (R : Row) (w : Fin 4 → ℝ) : Prop := Lb R w < x ∧ x < Ub R w

lemma Row.smem_of_inside {x : ℝ} {a b : Row} (h : a.inside b = true) (hx : Row.mem x a w)
    (hw : w ≠ 0) : Row.smem x b w := by
  unfold Row.inside at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨i0, i1⟩, i2⟩, i3⟩ := h
  obtain ⟨m0, m1, m2, m3, h0, h1, h2, h3, rfl⟩ := hx
  have s0 := IV.smem_of_inside i0 h0
  have s1 := IV.smem_of_inside i1 h1
  have s2 := IV.smem_of_inside i2 h2
  have s3 := IV.smem_of_inside i3 h3
  have hk : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 ∨ w 3 ≠ 0 := by
    by_contra hc; push Not at hc; apply hw; funext k
    fin_cases k <;> simp [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]
  unfold Row.smem Lb Ub
  have a0 := lb_le (v := w 0) (IV.mem_of_smem s0)
  have a1 := lb_le (v := w 1) (IV.mem_of_smem s1)
  have a2 := lb_le (v := w 2) (IV.mem_of_smem s2)
  have a3 := lb_le (v := w 3) (IV.mem_of_smem s3)
  have b0 := le_ub (v := w 0) (IV.mem_of_smem s0)
  have b1 := le_ub (v := w 1) (IV.mem_of_smem s1)
  have b2 := le_ub (v := w 2) (IV.mem_of_smem s2)
  have b3 := le_ub (v := w 3) (IV.mem_of_smem s3)
  rcases hk with hk | hk | hk | hk
  · have := lb_lt s0 hk; have := lt_ub s0 hk; constructor <;> linarith
  · have := lb_lt s1 hk; have := lt_ub s1 hk; constructor <;> linarith
  · have := lb_lt s2 hk; have := lt_ub s2 hk; constructor <;> linarith
  · have := lb_lt s3 hk; have := lt_ub s3 hk; constructor <;> linarith

lemma IV.ne_spec {a : IV} (h : a.ne = true) : toR a.lo ≤ toR a.hi := by
  unfold IV.ne at h; exact toR_le (of_decide_eq_true h)

lemma Row.nonempty {R : Row} (h : R.ne = true) : ∃ y, Row.mem y R w := by
  unfold Row.ne at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨i0, i1⟩, i2⟩, i3⟩ := h
  exact ⟨_, _, _, _, _, ⟨le_rfl, IV.ne_spec i0⟩, ⟨le_rfl, IV.ne_spec i1⟩, ⟨le_rfl, IV.ne_spec i2⟩,
    ⟨le_rfl, IV.ne_spec i3⟩, rfl⟩

lemma Row.mem_of_smem {x : ℝ} {R : Row} (h : Row.smem x R w) (hne : R.ne = true) :
    Row.mem x R w := by
  obtain ⟨y, hy⟩ := Row.nonempty (w := w) hne
  exact Row.mem_of_bounds hy h.1.le h.2.le

lemma Row.zero_mem {R : Row} (hne : R.ne = true) : Row.mem 0 R 0 := by
  obtain ⟨y, m0, m1, m2, m3, h0, h1, h2, h3, -⟩ := Row.nonempty (w := 0) hne
  exact ⟨m0, m1, m2, m3, h0, h1, h2, h3, by simp⟩

end

end Fig8C

-- ===== Lip =====

open ComplexConjugate

namespace Fig8

/-- The pair force `d / ‖d‖³` written through the inversion `u = (conj d)⁻¹`. -/
lemma force_eq (d : ℂ) (hd : d ≠ 0) :
    d / ((‖d‖ ^ 3 : ℝ) : ℂ) = (conj d)⁻¹ * ((‖(conj d)⁻¹‖ : ℝ) : ℂ) := by
  have hn : ‖d‖ ≠ 0 := norm_ne_zero_iff.mpr hd
  have hn' : ((‖d‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hn
  rw [norm_inv, Complex.norm_conj, Complex.inv_def, Complex.conj_conj, Complex.normSq_conj,
    Complex.normSq_eq_norm_sq]
  push_cast
  field_simp

lemma inv_conj_sub (d e : ℂ) (hd : d ≠ 0) (he : e ≠ 0) :
    ‖(conj d)⁻¹ - (conj e)⁻¹‖ = ‖d - e‖ / (‖d‖ * ‖e‖) := by
  have hc : conj d ≠ 0 := by simpa using hd
  have hc' : conj e ≠ 0 := by simpa using he
  rw [inv_sub_inv hc hc', norm_div, norm_mul, Complex.norm_conj, Complex.norm_conj, ← map_sub,
    Complex.norm_conj, norm_sub_rev]

lemma force_lip {ρ : ℝ} (hρ : 0 < ρ) {d e : ℂ} (hd : ρ ≤ ‖d‖) (he : ρ ≤ ‖e‖) :
    ‖d / ((‖d‖ ^ 3 : ℝ) : ℂ) - e / ((‖e‖ ^ 3 : ℝ) : ℂ)‖ ≤ 2 / ρ ^ 3 * ‖d - e‖ := by
  have hd0 : d ≠ 0 := by intro h; rw [h, norm_zero] at hd; linarith
  have he0 : e ≠ 0 := by intro h; rw [h, norm_zero] at he; linarith
  rw [force_eq d hd0, force_eq e he0]
  set u := (conj d)⁻¹
  set w := (conj e)⁻¹
  have hu : ‖u‖ = ‖d‖⁻¹ := by simp [u]
  have hw : ‖w‖ = ‖e‖⁻¹ := by simp [w]
  have hdu : ‖u - w‖ = ‖d - e‖ / (‖d‖ * ‖e‖) := inv_conj_sub d e hd0 he0
  have key : u * ((‖u‖ : ℝ) : ℂ) - w * ((‖w‖ : ℝ) : ℂ)
      = (u - w) * ((‖u‖ : ℝ) : ℂ) + w * (((‖u‖ - ‖w‖ : ℝ)) : ℂ) := by push_cast; ring
  rw [key]
  have hnd : 0 < ‖d‖ := by linarith
  have hne : 0 < ‖e‖ := by linarith
  have hb1 : ‖u‖ ≤ 1 / ρ := by rw [hu, one_div]; exact inv_anti₀ hρ hd
  have hb2 : ‖w‖ ≤ 1 / ρ := by rw [hw, one_div]; exact inv_anti₀ hρ he
  have htri : |‖u‖ - ‖w‖| ≤ ‖u - w‖ := abs_norm_sub_norm_le u w
  have hde : ‖d - e‖ / (‖d‖ * ‖e‖) ≤ ‖d - e‖ / (ρ * ρ) := by
    apply div_le_div_of_nonneg_left (norm_nonneg _) (by positivity)
    exact mul_le_mul hd he hρ.le hnd.le
  calc ‖(u - w) * ((‖u‖ : ℝ) : ℂ) + w * (((‖u‖ - ‖w‖ : ℝ)) : ℂ)‖
      ≤ ‖u - w‖ * ‖u‖ + ‖w‖ * |‖u‖ - ‖w‖| := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
          Real.norm_eq_abs, abs_norm]
    _ ≤ ‖u - w‖ * (1 / ρ) + (1 / ρ) * ‖u - w‖ := by
        gcongr
    _ = 2 / ρ * ‖u - w‖ := by ring
    _ ≤ 2 / ρ * (‖d - e‖ / (ρ * ρ)) := by rw [hdu]; gcongr
    _ = 2 / ρ ^ 3 * ‖d - e‖ := by field_simp

end Fig8

-- ===== Core =====

open ComplexConjugate Set Filter Topology

namespace Figure8

/-- pairwise separation by `ρ` -/
def Sep (ρ : ℝ) (q : Fin 3 → ℂ) : Prop := ∀ i j, i ≠ j → ρ ≤ ‖q j - q i‖

lemma accel_eq_sum (q : Fin 3 → ℂ) (i : Fin 3) :
    accel q i = ∑ j, (q j - q i) / ((‖q j - q i‖ ^ 3 : ℝ) : ℂ) := by
  unfold accel
  rw [Finset.sum_erase]
  simp

lemma accel_lip {ρ : ℝ} (hρ : 0 < ρ) {q q' : Fin 3 → ℂ} (hq : Sep ρ q) (hq' : Sep ρ q') :
    ‖accel q - accel q'‖ ≤ 8 / ρ ^ 3 * ‖q - q'‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply]
  unfold accel
  rw [← Finset.sum_sub_distrib]
  have hb : ∀ j ∈ Finset.univ.erase i,
      ‖(q j - q i) / ((‖q j - q i‖ ^ 3 : ℝ) : ℂ) - (q' j - q' i) / ((‖q' j - q' i‖ ^ 3 : ℝ) : ℂ)‖
        ≤ 4 / ρ ^ 3 * ‖q - q'‖ := by
    intro j hj
    have hij : j ≠ i := Finset.ne_of_mem_erase hj
    refine (Fig8.force_lip hρ (hq i j hij.symm) (hq' i j hij.symm)).trans ?_
    have h1 : ‖(q j - q i) - (q' j - q' i)‖ ≤ 2 * ‖q - q'‖ := by
      have e : (q j - q i) - (q' j - q' i) = (q - q') j - (q - q') i := by simp; ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      have := norm_le_pi_norm (q - q') j
      have := norm_le_pi_norm (q - q') i
      linarith
    calc 2 / ρ ^ 3 * ‖(q j - q i) - (q' j - q' i)‖ ≤ 2 / ρ ^ 3 * (2 * ‖q - q'‖) := by gcongr
      _ = 4 / ρ ^ 3 * ‖q - q'‖ := by ring
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum hb).trans ?_
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _)]
  simp only [Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num
  apply le_of_eq; ring

/-- the first-order Newton field on positions × velocities -/
noncomputable def F (p : (Fin 3 → ℂ) × (Fin 3 → ℂ)) : (Fin 3 → ℂ) × (Fin 3 → ℂ) := (p.2, accel p.1)

lemma F_lip {ρ : ℝ} (hρ : 0 < ρ) :
    LipschitzOnWith (Real.toNNReal (max 1 (8 / ρ ^ 3))) F {p | Sep ρ p.1} := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  intro p hp p' hp'
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_of_le_left zero_le_one)]
  simp only [F]
  rw [Prod.norm_def, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub]
  have h1 := accel_lip hρ hp hp'
  have hK : 0 ≤ max 1 (8 / ρ ^ 3) := le_max_of_le_left zero_le_one
  apply max_le
  · calc ‖p.2 - p'.2‖ ≤ max ‖p.1 - p'.1‖ ‖p.2 - p'.2‖ := le_max_right _ _
      _ ≤ max 1 (8 / ρ ^ 3) * max ‖p.1 - p'.1‖ ‖p.2 - p'.2‖ :=
        le_mul_of_one_le_left (le_max_of_le_left (norm_nonneg _)) (le_max_left _ _)
  · calc ‖accel p.1 - accel p'.1‖ ≤ 8 / ρ ^ 3 * ‖p.1 - p'.1‖ := h1
      _ ≤ max 1 (8 / ρ ^ 3) * max ‖p.1 - p'.1‖ ‖p.2 - p'.2‖ :=
        mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _) hK

/-- `y` solves Newton's equations (collision-free, `C²`) at time `t` -/
def IsSolAt (y : ℝ → Fin 3 → ℂ) (t : ℝ) : Prop :=
  (∀ i j, i ≠ j → y t i ≠ y t j) ∧ (∀ i, ContDiffAt ℝ 2 (fun s => y s i) t) ∧
    (∀ i, deriv (deriv fun s => y s i) t = accel (y t) i)

/-- position and velocity -/
noncomputable def lift (y : ℝ → Fin 3 → ℂ) (t : ℝ) : (Fin 3 → ℂ) × (Fin 3 → ℂ) :=
  (y t, fun i => deriv (fun s => y s i) t)

lemma hasDerivAt_lift {y : ℝ → Fin 3 → ℂ} {t : ℝ} (h : IsSolAt y t) :
    HasDerivAt (lift y) (F (lift y t)) t := by
  have h1 : HasDerivAt (fun s => y s) (fun i => deriv (fun s => y s i) t) t := by
    rw [hasDerivAt_pi]
    intro i
    exact ((h.2.1 i).differentiableAt (by norm_num)).hasDerivAt
  have h2 : HasDerivAt (fun s i => deriv (fun s => y s i) s) (accel (y t)) t := by
    rw [hasDerivAt_pi]
    intro i
    have hd : DifferentiableAt ℝ (deriv fun s => y s i) t :=
      ((h.2.1 i).derivWithin (m := 1) (by norm_num)).differentiableAt (by norm_num)
    rw [← h.2.2 i]
    exact hd.hasDerivAt
  exact h1.prodMk h2

lemma continuousAt_of_sol {y : ℝ → Fin 3 → ℂ} {t : ℝ} (h : IsSolAt y t) :
    ContinuousAt y t := (hasDerivAt_lift h).continuousAt.fst

/-- minimum pairwise distance (for `Fin 3`) -/
noncomputable def mind (q : Fin 3 → ℂ) : ℝ :=
  min (min ‖q 1 - q 0‖ ‖q 2 - q 0‖) ‖q 2 - q 1‖

lemma sep_mind (q : Fin 3 → ℂ) : Sep (mind q) q := by
  intro i j hij
  unfold mind
  have h10 := norm_sub_rev (q 1) (q 0)
  have h20 := norm_sub_rev (q 2) (q 0)
  have h21 := norm_sub_rev (q 2) (q 1)
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> simp [min_le_iff, h10, h20, h21]

lemma mind_pos {q : Fin 3 → ℂ} (h : ∀ i j, i ≠ j → q i ≠ q j) : 0 < mind q := by
  unfold mind
  have a := norm_pos_iff.mpr (sub_ne_zero.mpr (h 1 0 (by decide)))
  have b := norm_pos_iff.mpr (sub_ne_zero.mpr (h 2 0 (by decide)))
  have c := norm_pos_iff.mpr (sub_ne_zero.mpr (h 2 1 (by decide)))
  exact lt_min (lt_min a b) c

lemma continuous_mind : Continuous mind := by
  unfold mind; fun_prop

lemma sep_mono {ρ ρ' : ℝ} {q : Fin 3 → ℂ} (h : Sep ρ q) (hρ : ρ' ≤ ρ) : Sep ρ' q :=
  fun i j hij => hρ.trans (h i j hij)

/-- on a compact interval of solution times the separation is uniform -/
lemma exists_sep {y : ℝ → Fin 3 → ℂ} {a b : ℝ} (hab : a ≤ b)
    (hy : ∀ t ∈ Icc a b, IsSolAt y t) : ∃ ρ > 0, ∀ t ∈ Icc a b, Sep ρ (y t) := by
  have hc : ContinuousOn (fun t => mind (y t)) (Icc a b) := fun t ht =>
    (continuous_mind.continuousAt.comp (continuousAt_of_sol (hy t ht))).continuousWithinAt
  obtain ⟨t0, ht0, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hab) hc
  refine ⟨mind (y t0), mind_pos (hy t0 ht0).1, fun t ht => sep_mono (sep_mind _) (hmin ht)⟩

theorem sol_unique {y z : ℝ → Fin 3 → ℂ} {a b t₀ : ℝ}
    (hy : ∀ t ∈ Ioo a b, IsSolAt y t) (hz : ∀ t ∈ Ioo a b, IsSolAt z t)
    (ht₀ : t₀ ∈ Ioo a b) (h0 : lift y t₀ = lift z t₀) :
    ∀ t ∈ Ioo a b, lift y t = lift z t := by
  intro t ht
  -- an interval [a', b'] ⊂ (a,b) with t₀, t in its interior
  set a' := (a + min t₀ t) / 2
  set b' := (b + max t₀ t) / 2
  have hmin : a < min t₀ t := lt_min ht₀.1 ht.1
  have hmax : max t₀ t < b := max_lt ht₀.2 ht.2
  have ha' : a < a' := by simp only [a']; linarith
  have hb' : b' < b := by simp only [b']; linarith
  have ha'' : a' < min t₀ t := by simp only [a']; linarith
  have hb'' : max t₀ t < b' := by simp only [b']; linarith
  have hsub : Icc a' b' ⊆ Ioo a b := Icc_subset_Ioo ha' hb'
  have hab' : a' ≤ b' := by linarith [min_le_max (a := t₀) (b := t)]
  obtain ⟨ρ1, hρ1, hs1⟩ := exists_sep hab' (fun s hs => hy s (hsub hs))
  obtain ⟨ρ2, hρ2, hs2⟩ := exists_sep hab' (fun s hs => hz s (hsub hs))
  set ρ := min ρ1 ρ2
  have hρ : 0 < ρ := lt_min hρ1 hρ2
  have key := ODE_solution_unique_of_mem_Icc (v := fun _ => F) (s := fun _ => {p | Sep ρ p.1})
    (K := Real.toNNReal (max 1 (8 / ρ ^ 3))) (a := a') (b := b') (t₀ := t₀) (f := lift y)
    (g := lift z) (fun _ _ => F_lip hρ)
    ⟨lt_of_lt_of_le ha'' (min_le_left _ _), lt_of_le_of_lt (le_max_left _ _) hb''⟩
    (fun s hs => (hasDerivAt_lift (hy s (hsub hs))).continuousAt.continuousWithinAt)
    (fun s hs => hasDerivAt_lift (hy s (hsub (Ioo_subset_Icc_self hs))))
    (fun s hs => sep_mono (hs1 s (Ioo_subset_Icc_self hs)) (min_le_left _ _))
    (fun s hs => (hasDerivAt_lift (hz s (hsub hs))).continuousAt.continuousWithinAt)
    (fun s hs => hasDerivAt_lift (hz s (hsub (Ioo_subset_Icc_self hs))))
    (fun s hs => sep_mono (hs2 s (Ioo_subset_Icc_self hs)) (min_le_right _ _)) h0
  exact key ⟨by linarith [min_le_right t₀ t], by linarith [le_max_right t₀ t]⟩

end Figure8

-- ===== Exist =====

open ComplexConjugate Set Filter Topology

namespace Figure8

/-- regularized pair force -/
noncomputable def phiR (ρ : ℝ) (d : ℂ) : ℂ := d / (((max ‖d‖ ρ) ^ 3 : ℝ) : ℂ)

lemma phiR_eq {ρ : ℝ} {d : ℂ} (h : ρ ≤ ‖d‖) : phiR ρ d = d / ((‖d‖ ^ 3 : ℝ) : ℂ) := by
  simp [phiR, max_eq_left h]

lemma phiR_eq' {ρ : ℝ} {d : ℂ} (h : ‖d‖ ≤ ρ) : phiR ρ d = d / ((ρ ^ 3 : ℝ) : ℂ) := by
  simp [phiR, max_eq_right h]

lemma phiR_lip_in {ρ : ℝ} (hρ : 0 < ρ) {d e : ℂ} (hd : ‖d‖ ≤ ρ) (he : ‖e‖ ≤ ρ) :
    ‖phiR ρ d - phiR ρ e‖ ≤ 2 / ρ ^ 3 * ‖d - e‖ := by
  rw [phiR_eq' hd, phiR_eq' he, ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity), div_eq_inv_mul]
  gcongr
  rw [div_eq_mul_inv]; nlinarith [inv_pos.mpr (pow_pos hρ 3)]

lemma phiR_lip_out {ρ : ℝ} (hρ : 0 < ρ) {d e : ℂ} (hd : ρ ≤ ‖d‖) (he : ρ ≤ ‖e‖) :
    ‖phiR ρ d - phiR ρ e‖ ≤ 2 / ρ ^ 3 * ‖d - e‖ := by
  rw [phiR_eq hd, phiR_eq he]; exact Fig8.force_lip hρ hd he

lemma phiR_lip_mix {ρ : ℝ} (hρ : 0 < ρ) {d e : ℂ} (hd : ‖d‖ ≤ ρ) (he : ρ ≤ ‖e‖) :
    ‖phiR ρ d - phiR ρ e‖ ≤ 2 / ρ ^ 3 * ‖d - e‖ := by
  set c : ℝ → ℂ := fun s => d + (s : ℂ) * (e - d)
  have hc : ContinuousOn (fun s => ‖c s‖) (Icc 0 1) := by
    apply Continuous.continuousOn; simp only [c]; fun_prop
  have h0 : c 0 = d := by simp [c]
  have h1 : c 1 = e := by simp [c]
  obtain ⟨s, hs, hcs⟩ : ∃ s ∈ Icc (0:ℝ) 1, ‖c s‖ = ρ := by
    have := intermediate_value_Icc (zero_le_one) hc
    have hm : ρ ∈ Icc ‖c 0‖ ‖c 1‖ := by rw [h0, h1]; exact ⟨hd, he⟩
    exact this hm
  have e1 : d - c s = -((s : ℂ) * (e - d)) := by simp [c]
  have e2 : c s - e = (((1 - s : ℝ)) : ℂ) * (d - e) := by simp [c]; ring
  have n1 : ‖d - c s‖ = s * ‖d - e‖ := by
    rw [e1, norm_neg, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hs.1,
      norm_sub_rev]
  have n2 : ‖c s - e‖ = (1 - s) * ‖d - e‖ := by
    rw [e2, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith [hs.2])]
  calc ‖phiR ρ d - phiR ρ e‖ = ‖(phiR ρ d - phiR ρ (c s)) + (phiR ρ (c s) - phiR ρ e)‖ := by
        ring_nf
    _ ≤ ‖phiR ρ d - phiR ρ (c s)‖ + ‖phiR ρ (c s) - phiR ρ e‖ := norm_add_le _ _
    _ ≤ 2 / ρ ^ 3 * ‖d - c s‖ + 2 / ρ ^ 3 * ‖c s - e‖ :=
        add_le_add (phiR_lip_in hρ hd hcs.le) (phiR_lip_out hρ hcs.ge he)
    _ = 2 / ρ ^ 3 * ‖d - e‖ := by rw [n1, n2]; ring

lemma phiR_lip {ρ : ℝ} (hρ : 0 < ρ) (d e : ℂ) :
    ‖phiR ρ d - phiR ρ e‖ ≤ 2 / ρ ^ 3 * ‖d - e‖ := by
  rcases le_total ‖d‖ ρ with hd | hd <;> rcases le_total ‖e‖ ρ with he | he
  · exact phiR_lip_in hρ hd he
  · exact phiR_lip_mix hρ hd he
  · rw [norm_sub_rev, norm_sub_rev d]; exact phiR_lip_mix hρ he hd
  · exact phiR_lip_out hρ hd he

lemma phiR_bound {ρ : ℝ} (hρ : 0 < ρ) (d : ℂ) : ‖phiR ρ d‖ ≤ 1 / ρ ^ 2 := by
  unfold phiR
  have hm : 0 < max ‖d‖ ρ := lt_max_of_lt_right hρ
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity),
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h1 : ‖d‖ ≤ max ‖d‖ ρ := le_max_left _ _
  have h2 : ρ ≤ max ‖d‖ ρ := le_max_right _ _
  calc ‖d‖ * ρ ^ 2 ≤ max ‖d‖ ρ * (max ‖d‖ ρ) ^ 2 := by gcongr
    _ = 1 * max ‖d‖ ρ ^ 3 := by ring

/-- regularized acceleration -/
noncomputable def accelR (ρ : ℝ) (q : Fin 3 → ℂ) (i : Fin 3) : ℂ := ∑ j, phiR ρ (q j - q i)

lemma accelR_eq {ρ : ℝ} {q : Fin 3 → ℂ} (h : Sep ρ q) (_hρ : 0 < ρ) : accelR ρ q = accel q := by
  funext i
  rw [accel_eq_sum]
  unfold accelR
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij; simp [phiR]
  · exact phiR_eq (h i j hij)

lemma accelR_lip {ρ : ℝ} (hρ : 0 < ρ) (q q' : Fin 3 → ℂ) :
    ‖accelR ρ q - accelR ρ q'‖ ≤ 12 / ρ ^ 3 * ‖q - q'‖ := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  rw [Pi.sub_apply]
  unfold accelR
  rw [← Finset.sum_sub_distrib]
  have hb : ∀ j ∈ (Finset.univ : Finset (Fin 3)),
      ‖phiR ρ (q j - q i) - phiR ρ (q' j - q' i)‖ ≤ 4 / ρ ^ 3 * ‖q - q'‖ := by
    intro j _
    refine (phiR_lip hρ _ _).trans ?_
    have h1 : ‖(q j - q i) - (q' j - q' i)‖ ≤ 2 * ‖q - q'‖ := by
      have e : (q j - q i) - (q' j - q' i) = (q - q') j - (q - q') i := by simp; ring
      rw [e]
      refine (norm_sub_le _ _).trans ?_
      have := norm_le_pi_norm (q - q') j
      have := norm_le_pi_norm (q - q') i
      linarith
    calc 2 / ρ ^ 3 * ‖(q j - q i) - (q' j - q' i)‖ ≤ 2 / ρ ^ 3 * (2 * ‖q - q'‖) := by gcongr
      _ = 4 / ρ ^ 3 * ‖q - q'‖ := by ring
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum hb).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_of_eq; push_cast; ring

lemma accelR_bound {ρ : ℝ} (hρ : 0 < ρ) (q : Fin 3 → ℂ) : ‖accelR ρ q‖ ≤ 3 / ρ ^ 2 := by
  rw [pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  unfold accelR
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun j _ => phiR_bound hρ (q j - q i)).trans ?_
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply le_of_eq; push_cast; ring


abbrev PS := (Fin 3 → ℂ) × (Fin 3 → ℂ)

/-- regularized first-order field -/
noncomputable def FR (ρ : ℝ) (p : PS) : PS := (p.2, accelR ρ p.1)

lemma FR_lip {ρ : ℝ} (hρ : 0 < ρ) :
    LipschitzWith (Real.toNNReal (max 1 (12 / ρ ^ 3))) (FR ρ) := by
  apply LipschitzWith.of_dist_le_mul
  intro p p'
  rw [dist_eq_norm, dist_eq_norm, Real.coe_toNNReal _ (le_max_of_le_left zero_le_one)]
  simp only [FR]
  rw [Prod.norm_def, Prod.norm_def]
  simp only [Prod.fst_sub, Prod.snd_sub]
  have h1 := accelR_lip hρ p.1 p'.1
  have hK : 0 ≤ max 1 (12 / ρ ^ 3) := le_max_of_le_left zero_le_one
  apply max_le
  · calc ‖p.2 - p'.2‖ ≤ max ‖p.1 - p'.1‖ ‖p.2 - p'.2‖ := le_max_right _ _
      _ ≤ max 1 (12 / ρ ^ 3) * max ‖p.1 - p'.1‖ ‖p.2 - p'.2‖ :=
        le_mul_of_one_le_left (le_max_of_le_left (norm_nonneg _)) (le_max_left _ _)
  · calc ‖accelR ρ p.1 - accelR ρ p'.1‖ ≤ 12 / ρ ^ 3 * ‖p.1 - p'.1‖ := h1
      _ ≤ max 1 (12 / ρ ^ 3) * max ‖p.1 - p'.1‖ ‖p.2 - p'.2‖ :=
        mul_le_mul (le_max_right _ _) (le_max_left _ _) (norm_nonneg _) hK

lemma FR_bound {ρ : ℝ} (hρ : 0 < ρ) (p : PS) : ‖FR ρ p‖ ≤ ‖p‖ + 3 / ρ ^ 2 := by
  simp only [FR]
  rw [Prod.norm_def]
  have h1 : ‖p.2‖ ≤ ‖p‖ := norm_snd_le p
  have h2 := accelR_bound hρ p.1
  have h3 : 0 ≤ 3 / ρ ^ 2 := by positivity
  apply max_le <;> linarith [norm_nonneg p]

/-- global solution of the regularized system on `(-3/4, 3/4)` -/
theorem existsR {ρ : ℝ} (hρ : 0 < ρ) (x₀ : PS) :
    ∃ α : ℝ → PS, α 0 = x₀ ∧ ∀ t ∈ Ioo (-(3/4) : ℝ) (3/4), HasDerivAt α (FR ρ (α t)) t := by
  set A : ℝ := 3 * ‖x₀‖ + 9 / ρ ^ 2
  have hA : 0 ≤ A := by positivity
  set Lr : ℝ := ‖x₀‖ + A + 3 / ρ ^ 2
  have hL : 0 ≤ Lr := by positivity
  let t₀ : Icc (-(3/4) : ℝ) (3/4) := ⟨0, by norm_num, by norm_num⟩
  have hf : IsPicardLindelof (fun _ => FR ρ) t₀ x₀ ⟨A, hA⟩ 0 ⟨Lr, hL⟩
      (Real.toNNReal (max 1 (12 / ρ ^ 3))) := by
    apply IsPicardLindelof.of_time_independent
    · intro x hx
      rw [Metric.mem_closedBall, dist_eq_norm] at hx
      show ‖FR ρ x‖ ≤ Lr
      refine (FR_bound hρ x).trans ?_
      have : ‖x‖ ≤ ‖x₀‖ + ‖x - x₀‖ := by
        calc ‖x‖ = ‖x₀ + (x - x₀)‖ := by rw [add_sub_cancel]
          _ ≤ _ := norm_add_le _ _
      change ‖x - x₀‖ ≤ A at hx
      simp only [Lr]; linarith
    · exact (FR_lip hρ).lipschitzOnWith
    · change Lr * max ((3/4 : ℝ) - 0) (0 - -(3/4)) ≤ A - 0
      simp only [Lr, A]
      norm_num
      have : (9:ℝ) / ρ ^ 2 = 3 * (3 / ρ ^ 2) := by ring
      linarith
  obtain ⟨α, h0, hd⟩ := hf.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  refine ⟨α, h0, fun t ht => ?_⟩
  exact (hd t (Ioo_subset_Icc_self ht)).hasDerivAt (Icc_mem_nhds ht.1 ht.2)

lemma accelR_continuous {ρ : ℝ} (hρ : 0 < ρ) : Continuous (accelR ρ) :=
  (LipschitzWith.of_dist_le_mul fun q q' => by
    rw [dist_eq_norm, dist_eq_norm]
    exact (accelR_lip hρ q q').trans (le_of_eq (by
      rw [Real.coe_toNNReal _ (by positivity)])) : LipschitzWith (Real.toNNReal (12 / ρ ^ 3)) _).continuous

/-- a regularized solution is a true solution wherever the bodies are `ρ`-separated -/
theorem isSolAt_of_R {ρ : ℝ} (hρ : 0 < ρ) {a b : ℝ} {α : ℝ → PS}
    (hα : ∀ t ∈ Ioo a b, HasDerivAt α (FR ρ (α t)) t) {t : ℝ} (ht : t ∈ Ioo a b)
    (hs : Sep ρ (α t).1) : IsSolAt (fun s => (α s).1) t := by
  set I := Ioo a b
  have hI : IsOpen I := isOpen_Ioo
  have hy : ∀ i, ∀ s ∈ I, HasDerivAt (fun s => (α s).1 i) ((α s).2 i) s := fun i s hs' =>
    (hasDerivAt_pi.mp (hα s hs').fst) i
  have hw : ∀ i, ∀ s ∈ I, HasDerivAt (fun s => (α s).2 i) (accelR ρ (α s).1 i) s := fun i s hs' =>
    (hasDerivAt_pi.mp (hα s hs').snd) i
  have hαc : ContinuousOn α I := fun s hs' => (hα s hs').continuousAt.continuousWithinAt
  have hg : ∀ i, ContinuousOn (fun s => accelR ρ (α s).1 i) I := fun i =>
    ((continuous_apply i).comp (accelR_continuous hρ)).comp_continuousOn
      (continuous_fst.comp_continuousOn hαc)
  have hw1 : ∀ i, ContDiffOn ℝ 1 (fun s => (α s).2 i) I := by
    intro i
    rw [show (1 : WithTop ℕ∞) = 0 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hI]
    refine ⟨fun s hs' => (hw i s hs').differentiableAt.differentiableWithinAt, by simp, ?_⟩
    rw [contDiffOn_zero]
    exact (hg i).congr fun s hs' => (hw i s hs').deriv
  have hy2 : ∀ i, ContDiffOn ℝ 2 (fun s => (α s).1 i) I := by
    intro i
    rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiffOn_succ_iff_deriv_of_isOpen hI]
    refine ⟨fun s hs' => (hy i s hs').differentiableAt.differentiableWithinAt, by simp, ?_⟩
    exact (hw1 i).congr fun s hs' => (hy i s hs').deriv
  refine ⟨?_, fun i => (hy2 i).contDiffAt (hI.mem_nhds ht), fun i => ?_⟩
  · intro i j hij h
    have := hs i j hij
    simp only at h
    rw [h, sub_self, norm_zero] at this
    linarith
  · have he : deriv (fun s => (α s).1 i) =ᶠ[𝓝 t] fun s => (α s).2 i :=
      Filter.eventually_of_mem (hI.mem_nhds ht) fun s hs' => (hy i s hs').deriv
    rw [he.deriv_eq, (hw i t ht).deriv, accelR_eq hs hρ]

end Figure8

-- ===== Deriv =====

open ComplexConjugate Set Filter Topology

namespace Figure8

/-- derivative of the pair force `d/‖d‖³` in direction `e` -/
noncomputable def jf (d e : ℂ) : ℂ :=
  e / ((‖d‖ ^ 3 : ℝ) : ℂ) - d * ((3 * (d.re * e.re + d.im * e.im) / ‖d‖ ^ 5 : ℝ) : ℂ)

lemma hasDerivAt_re {d : ℝ → ℂ} {e : ℂ} {t : ℝ} (hd : HasDerivAt d e t) :
    HasDerivAt (fun s => (d s).re) e.re t := by
  have := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t hd
  exact this

lemma hasDerivAt_im {d : ℝ → ℂ} {e : ℂ} {t : ℝ} (hd : HasDerivAt d e t) :
    HasDerivAt (fun s => (d s).im) e.im t := by
  have := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hd
  exact this

lemma norm_eq_sqrt' (z : ℂ) : ‖z‖ = Real.sqrt (z.re ^ 2 + z.im ^ 2) := by
  rw [Complex.norm_eq_sqrt_sq_add_sq]

theorem hasDerivAt_force {d : ℝ → ℂ} {e : ℂ} {t : ℝ} (hd : HasDerivAt d e t) (h0 : d t ≠ 0) :
    HasDerivAt (fun s => d s / ((‖d s‖ ^ 3 : ℝ) : ℂ)) (jf (d t) e) t := by
  set N := fun s => (d s).re ^ 2 + (d s).im ^ 2
  have hN : HasDerivAt N (2 * (d t).re * e.re + 2 * (d t).im * e.im) t := by
    have h1 := (hasDerivAt_re hd).pow 2
    have h2 := (hasDerivAt_im hd).pow 2
    exact (h1.add h2).congr_deriv (by push_cast; ring)
  have hn0 : 0 < ‖d t‖ := norm_pos_iff.mpr h0
  have hNt : N t = ‖d t‖ ^ 2 := by
    simp only [N]; rw [norm_eq_sqrt', Real.sq_sqrt (by positivity)]
  have hN0 : N t ≠ 0 := by rw [hNt]; positivity
  have hsq := hN.sqrt hN0
  have hnorm : (fun s => Real.sqrt (N s)) = fun s => ‖d s‖ := by
    funext s; simp only [N]; rw [norm_eq_sqrt']
  rw [hnorm] at hsq
  have hst : Real.sqrt (N t) = ‖d t‖ := by rw [hNt, Real.sqrt_sq hn0.le]
  rw [hst] at hsq
  have h3 := (hsq.pow 3).inv (pow_ne_zero 3 hn0.ne')
  have h4 := h3.ofReal_comp
  have h5 := hd.mul h4
  have heq : (fun s => d s / ((‖d s‖ ^ 3 : ℝ) : ℂ)) = fun s => d s * (((‖d s‖ ^ 3)⁻¹ : ℝ) : ℂ) := by
    funext s; rw [div_eq_mul_inv]; push_cast; rfl
  rw [heq]
  refine h5.congr_deriv ?_
  unfold jf
  have hn : ‖d t‖ ≠ 0 := hn0.ne'
  have hb : (-(↑(3:ℕ) * ‖d t‖ ^ (3 - 1) * ((2 * (d t).re * e.re + 2 * (d t).im * e.im) / (2 * ‖d t‖))) /
      ((fun s => ‖d s‖) ^ 3) t ^ 2) = -(3 * ((d t).re * e.re + (d t).im * e.im) / ‖d t‖ ^ 5) := by
    simp only [Pi.pow_apply]; field_simp; ring
  rw [hb]
  simp only [Pi.inv_apply, Pi.pow_apply]
  rw [div_eq_mul_inv]; push_cast; ring

end Figure8

-- ===== PairS =====

open ComplexConjugate Set

namespace Fig8C

def P2.mem (z : ℂ) (p : P2) : Prop := IV.mem z.re p.x ∧ IV.mem z.im p.y

lemma P2.add_mem {z w : ℂ} {a b : P2} (hz : P2.mem z a) (hw : P2.mem w b) :
    P2.mem (z + w) (a.add b) := ⟨by simpa [P2.add] using IV.add_mem hz.1 hw.1, by simpa [P2.add] using IV.add_mem hz.2 hw.2⟩
lemma P2.sub_mem {z w : ℂ} {a b : P2} (hz : P2.mem z a) (hw : P2.mem w b) :
    P2.mem (z - w) (a.sub b) := ⟨by simpa [P2.sub] using IV.sub_mem hz.1 hw.1, by simpa [P2.sub] using IV.sub_mem hz.2 hw.2⟩
lemma P2.neg_mem {z : ℂ} {a : P2} (hz : P2.mem z a) : P2.mem (-z) a.neg :=
  ⟨by simpa [P2.neg] using IV.neg_mem hz.1, by simpa [P2.neg] using IV.neg_mem hz.2⟩
lemma P2.smul_mem {c : ℝ} {z : ℂ} {C : IV} {a : P2} (hc : IV.mem c C) (hz : P2.mem z a) :
    P2.mem ((c : ℂ) * z) (a.smul C) :=
  ⟨by simpa [P2.smul] using IV.mul_mem hc hz.1, by simpa [P2.smul] using IV.mul_mem hc hz.2⟩

lemma r2_mem {z : ℂ} {d : P2} (hz : P2.mem z d) : IV.mem (z.re ^ 2 + z.im ^ 2) (r2 d) :=
  IV.add_mem (IV.sq_mem hz.1) (IV.sq_mem hz.2)

lemma norm_sq' (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [Figure8.norm_eq_sqrt', Real.sq_sqrt (by positivity)]

lemma r3_mem {z : ℂ} {d : P2} (hz : P2.mem z d) : IV.mem (‖z‖ ^ 3) (r3 d) := by
  have h1 := r2_mem hz
  have h2 := IV.sqrt_mem h1 (by positivity)
  have := IV.mul_mem h1 h2
  rw [← Figure8.norm_eq_sqrt', ← norm_sq'] at this
  convert this using 1
  · ring
  · rfl

lemma pairOK_spec {z : ℂ} {d : P2} (hz : P2.mem z d) (h : pairOK d = true) :
    1 / 2 < ‖z‖ ∧ 0 < (r3 d).lo ∧ 0 < (r2 d).lo := by
  unfold pairOK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨?_, h.2, ?_⟩
  · have h1 := (r2_mem hz).1
    have h2 : toR (S / 4) < toR (r2 d).lo := toR_lt h.1
    have h3 : toR (S / 4) = 1 / 4 := by unfold toR S; norm_num
    rw [← norm_sq'] at h1
    have : (1 / 2 : ℝ) ^ 2 < ‖z‖ ^ 2 := by nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) this
  · have : (0 : Int) ≤ S / 4 := by unfold S; norm_num
    omega

lemma force_mem {z : ℂ} {d : P2} (hz : P2.mem z d) (h : pairOK d = true) :
    P2.mem (z / ((‖z‖ ^ 3 : ℝ) : ℂ)) (force d) := by
  obtain ⟨-, h3, -⟩ := pairOK_spec hz h
  have hi := IV.inv_mem (r3_mem hz) h3
  have := P2.smul_mem hi hz
  rw [div_eq_inv_mul]; push_cast at this ⊢; exact this

lemma jforce_mem {z w : ℂ} {d e : P2} (hz : P2.mem z d) (hw : P2.mem w e) (h : pairOK d = true) :
    P2.mem (Figure8.jf z w) (jforce d e) := by
  obtain ⟨hn, h3, h2⟩ := pairOK_spec hz h
  have hzn : 0 < ‖z‖ := by linarith
  have hri := IV.inv_mem (r3_mem hz) h3
  have hr2i := IV.inv_mem (r2_mem hz) h2
  have hde := IV.add_mem (IV.mul_mem hz.1 hw.1) (IV.mul_mem hz.2 hw.2)
  have h3m : IV.mem 3 three := by unfold three IV.mem toR S; norm_num
  have hc := IV.mul_mem (IV.mul_mem h3m hde) (IV.mul_mem hri hr2i)
  have ex := IV.sub_mem (IV.mul_mem hw.1 hri) (IV.mul_mem hz.1 hc)
  have ey := IV.sub_mem (IV.mul_mem hw.2 hri) (IV.mul_mem hz.2 hc)
  have k : (z.re ^ 2 + z.im ^ 2)⁻¹ = (‖z‖ ^ 2)⁻¹ := by rw [norm_sq']
  rw [k] at ex ey
  have hz5 : (‖z‖ ^ 5)⁻¹ = (‖z‖ ^ 3)⁻¹ * (‖z‖ ^ 2)⁻¹ := by rw [← mul_inv, ← pow_add]
  unfold Figure8.jf
  constructor
  · rw [Complex.sub_re, Complex.div_ofReal_re, Complex.re_mul_ofReal, div_eq_mul_inv,
      div_eq_mul_inv, hz5]
    convert ex using 1; rfl
  · rw [Complex.sub_im, Complex.div_ofReal_im, Complex.im_mul_ofReal, div_eq_mul_inv,
      div_eq_mul_inv, hz5]
    convert ey using 1; rfl

end Fig8C

-- ===== AccS =====

open ComplexConjugate Set Figure8

namespace Fig8C

/-- the jerk `d/dt accel(q)` along velocity `v` -/
noncomputable def jerk (q v : Fin 3 → ℂ) (i : Fin 3) : ℂ := ∑ j, jf (q j - q i) (v j - v i)

lemma f_neg (d : ℂ) : (-d) / ((‖-d‖ ^ 3 : ℝ) : ℂ) = -(d / ((‖d‖ ^ 3 : ℝ) : ℂ)) := by
  rw [norm_neg, neg_div]

lemma jf_neg (d e : ℂ) : jf (-d) (-e) = -jf d e := by
  unfold jf; simp only [norm_neg, Complex.neg_re, Complex.neg_im]
  push_cast; ring

lemma jf_zero (e : ℂ) : jf 0 e = 0 := by simp [jf]

lemma accel_0 (q : Fin 3 → ℂ) : accel q 0 =
    (q 1 - q 0) / ((‖q 1 - q 0‖ ^ 3 : ℝ) : ℂ) + (q 2 - q 0) / ((‖q 2 - q 0‖ ^ 3 : ℝ) : ℂ) := by
  rw [accel_eq_sum, Fin.sum_univ_three]; simp
lemma accel_1 (q : Fin 3 → ℂ) : accel q 1 =
    (q 2 - q 1) / ((‖q 2 - q 1‖ ^ 3 : ℝ) : ℂ) - (q 1 - q 0) / ((‖q 1 - q 0‖ ^ 3 : ℝ) : ℂ) := by
  rw [accel_eq_sum, Fin.sum_univ_three]
  have : q 0 - q 1 = -(q 1 - q 0) := by ring
  rw [this, f_neg]; simp; ring
lemma accel_2 (q : Fin 3 → ℂ) : accel q 2 =
    -((q 2 - q 0) / ((‖q 2 - q 0‖ ^ 3 : ℝ) : ℂ) + (q 2 - q 1) / ((‖q 2 - q 1‖ ^ 3 : ℝ) : ℂ)) := by
  rw [accel_eq_sum, Fin.sum_univ_three]
  have h1 : q 0 - q 2 = -(q 2 - q 0) := by ring
  have h2 : q 1 - q 2 = -(q 2 - q 1) := by ring
  rw [h1, h2, f_neg, f_neg]; simp; ring

lemma jerk_0 (q v : Fin 3 → ℂ) : jerk q v 0 = jf (q 1 - q 0) (v 1 - v 0) + jf (q 2 - q 0) (v 2 - v 0) := by
  unfold jerk; rw [Fin.sum_univ_three]; simp [jf_zero]
lemma jerk_1 (q v : Fin 3 → ℂ) : jerk q v 1 = jf (q 2 - q 1) (v 2 - v 1) - jf (q 1 - q 0) (v 1 - v 0) := by
  unfold jerk; rw [Fin.sum_univ_three]
  have h1 : q 0 - q 1 = -(q 1 - q 0) := by ring
  have h2 : v 0 - v 1 = -(v 1 - v 0) := by ring
  rw [h1, h2, jf_neg]; simp [jf_zero]; ring
lemma jerk_2 (q v : Fin 3 → ℂ) : jerk q v 2 = -(jf (q 2 - q 0) (v 2 - v 0) + jf (q 2 - q 1) (v 2 - v 1)) := by
  unfold jerk; rw [Fin.sum_univ_three]
  have h1 : q 0 - q 2 = -(q 2 - q 0) := by ring
  have h2 : v 0 - v 2 = -(v 2 - v 0) := by ring
  have h3 : q 1 - q 2 = -(q 2 - q 1) := by ring
  have h4 : v 1 - v 2 = -(v 2 - v 1) := by ring
  rw [h1, h2, h3, h4, jf_neg, jf_neg]; simp [jf_zero]; ring

/-- state membership -/
def St.mem (x : PS) (B : St) : Prop :=
  P2.mem (x.1 0) B.q0 ∧ P2.mem (x.1 1) B.q1 ∧ P2.mem (x.1 2) B.q2 ∧
  P2.mem (x.2 0) B.v0 ∧ P2.mem (x.2 1) B.v1 ∧ P2.mem (x.2 2) B.v2

lemma okSt_spec {x : PS} {B : St} (hx : St.mem x B) (h : okSt B = true) :
    pairOK (B.q1.sub B.q0) = true ∧ pairOK (B.q2.sub B.q0) = true ∧ pairOK (B.q2.sub B.q1) = true := by
  unfold okSt at h; simp only [Bool.and_eq_true] at h; exact ⟨h.1.1, h.1.2, h.2⟩

lemma okSt_sep {x : PS} {B : St} (hx : St.mem x B) (h : okSt B = true) :
    ∀ i j, i ≠ j → 1 / 2 < ‖x.1 j - x.1 i‖ := by
  obtain ⟨h1, h2, h3⟩ := okSt_spec hx h
  obtain ⟨m0, m1, m2, -⟩ := hx
  have a := (pairOK_spec (P2.sub_mem m1 m0) h1).1
  have b := (pairOK_spec (P2.sub_mem m2 m0) h2).1
  have c := (pairOK_spec (P2.sub_mem m2 m1) h3).1
  have a' : ‖x.1 0 - x.1 1‖ = ‖x.1 1 - x.1 0‖ := norm_sub_rev _ _
  have b' : ‖x.1 0 - x.1 2‖ = ‖x.1 2 - x.1 0‖ := norm_sub_rev _ _
  have c' : ‖x.1 1 - x.1 2‖ = ‖x.1 2 - x.1 1‖ := norm_sub_rev _ _
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

lemma okSt_Sep {x : PS} {B : St} (hx : St.mem x B) (h : okSt B = true) : Sep (1 / 2) x.1 :=
  fun i j hij => (okSt_sep hx h i j hij).le

lemma acc_mem {x : PS} {B : St} (hx : St.mem x B) (h : okSt B = true) :
    P2.mem (accel x.1 0) (acc0 B) ∧ P2.mem (accel x.1 1) (acc1 B) ∧ P2.mem (accel x.1 2) (acc2 B) := by
  obtain ⟨h1, h2, h3⟩ := okSt_spec hx h
  obtain ⟨m0, m1, m2, -⟩ := hx
  have a := force_mem (P2.sub_mem m1 m0) h1
  have b := force_mem (P2.sub_mem m2 m0) h2
  have c := force_mem (P2.sub_mem m2 m1) h3
  refine ⟨?_, ?_, ?_⟩
  · rw [accel_0]; exact P2.add_mem a b
  · rw [accel_1]; exact P2.sub_mem c a
  · rw [accel_2]; exact P2.neg_mem (P2.add_mem b c)

lemma jrk_mem {x : PS} {B : St} (hx : St.mem x B) (h : okSt B = true) :
    P2.mem (jerk x.1 x.2 0) (jrk0 B) ∧ P2.mem (jerk x.1 x.2 1) (jrk1 B) ∧
      P2.mem (jerk x.1 x.2 2) (jrk2 B) := by
  obtain ⟨h1, h2, h3⟩ := okSt_spec hx h
  obtain ⟨m0, m1, m2, n0, n1, n2⟩ := hx
  have a := jforce_mem (P2.sub_mem m1 m0) (P2.sub_mem n1 n0) h1
  have b := jforce_mem (P2.sub_mem m2 m0) (P2.sub_mem n2 n0) h2
  have c := jforce_mem (P2.sub_mem m2 m1) (P2.sub_mem n2 n1) h3
  refine ⟨?_, ?_, ?_⟩
  · rw [jerk_0]; exact P2.add_mem a b
  · rw [jerk_1]; exact P2.sub_mem c a
  · rw [jerk_2]; exact P2.neg_mem (P2.add_mem b c)

theorem hasDerivAt_accel {γ : ℝ → Fin 3 → ℂ} {w : Fin 3 → ℂ} {t : ℝ} (hγ : HasDerivAt γ w t)
    (hs : ∀ i j, i ≠ j → γ t i ≠ γ t j) (i : Fin 3) :
    HasDerivAt (fun s => accel (γ s) i) (jerk (γ t) w i) t := by
  have hc : ∀ k, HasDerivAt (fun s => γ s k) (w k) t := fun k => hasDerivAt_pi.mp hγ k
  simp_rw [accel_eq_sum]
  unfold jerk
  apply HasDerivAt.fun_sum
  intro j _
  by_cases hij : j = i
  · subst hij
    have : (fun s => (γ s j - γ s j) / ((‖γ s j - γ s j‖ ^ 3 : ℝ) : ℂ)) = fun _ => 0 := by
      funext s; simp
    rw [this, sub_self, jf_zero]; exact hasDerivAt_const _ _
  · exact hasDerivAt_force ((hc j).sub (hc i)) (sub_ne_zero.mpr (hs j i hij))

end Fig8C

-- ===== StepS =====

open ComplexConjugate Set Figure8

namespace Fig8C

/-! ### complex-coordinate MVT / Taylor -/

lemma p2_mvt {z z' : ℝ → ℂ} {s : ℝ} (hs : 0 < s) (hd : ∀ r ∈ Icc 0 s, HasDerivAt z (z' r) r)
    {X G H0 : _} (h0 : P2.mem (z 0) X) (hG : ∀ r ∈ Ioo 0 s, P2.mem (z' r) G)
    (hsH : IV.mem s H0) : P2.mem (z s) (X.add (G.smul H0)) := by
  obtain ⟨c1, hc1, e1⟩ := mvt1 hs (fun r hr => hasDerivAt_re (hd r hr))
  obtain ⟨c2, hc2, e2⟩ := mvt1 hs (fun r hr => hasDerivAt_im (hd r hr))
  constructor
  · show IV.mem (z s).re (X.x.add (H0.mul G.x))
    rw [e1]; exact IV.add_mem h0.1 (IV.mul_mem hsH (hG c1 hc1).1)
  · show IV.mem (z s).im (X.y.add (H0.mul G.y))
    rw [e2]; exact IV.add_mem h0.2 (IV.mul_mem hsH (hG c2 hc2).2)

lemma p2_taylor3 {z z1 z2 z3 : ℝ → ℂ} {h : ℝ} (hh : 0 < h)
    (d0 : ∀ s ∈ Icc 0 h, HasDerivAt z (z1 s) s) (d1 : ∀ s ∈ Icc 0 h, HasDerivAt z1 (z2 s) s)
    (d2 : ∀ s ∈ Icc 0 h, HasDerivAt z2 (z3 s) s)
    {X V A J H H2 H3 : _} (hJ : ∀ s ∈ Ioo 0 h, P2.mem (z3 s) J)
    (hX : P2.mem (z 0) X) (hV : P2.mem (z1 0) V) (hA : P2.mem (z2 0) A)
    (hH : IV.mem h H) (hH2 : IV.mem (h ^ 2 / 2) H2) (hH3 : IV.mem (h ^ 3 / 6) H3) :
    P2.mem (z h) (((X.add (V.smul H)).add (A.smul H2)).add (J.smul H3)) := by
  obtain ⟨c1, hc1, e1⟩ := taylor3_mem hh (fun s hs => hasDerivAt_re (d0 s hs))
    (fun s hs => hasDerivAt_re (d1 s hs)) (fun s hs => hasDerivAt_re (d2 s hs))
    (J := J.x) (fun s hs => (hJ s hs).1)
  obtain ⟨c2, hc2, e2⟩ := taylor3_mem hh (fun s hs => hasDerivAt_im (d0 s hs))
    (fun s hs => hasDerivAt_im (d1 s hs)) (fun s hs => hasDerivAt_im (d2 s hs))
    (J := J.y) (fun s hs => (hJ s hs).2)
  constructor
  · show IV.mem (z h).re (((X.x.add (H.mul V.x)).add (H2.mul A.x)).add (H3.mul J.x))
    rw [e1]
    exact IV.add_mem (IV.add_mem (IV.add_mem hX.1 (IV.mul_mem hH hV.1)) (IV.mul_mem hH2 hA.1))
      (IV.mul_mem hH3 hc1)
  · show IV.mem (z h).im (((X.y.add (H.mul V.y)).add (H2.mul A.y)).add (H3.mul J.y))
    rw [e2]
    exact IV.add_mem (IV.add_mem (IV.add_mem hX.2 (IV.mul_mem hH hV.2)) (IV.mul_mem hH2 hA.2))
      (IV.mul_mem hH3 hc2)

lemma p2_taylor2 {z z1 z2 : ℝ → ℂ} {h : ℝ} (hh : 0 < h)
    (d0 : ∀ s ∈ Icc 0 h, HasDerivAt z (z1 s) s) (d1 : ∀ s ∈ Icc 0 h, HasDerivAt z1 (z2 s) s)
    {X A J H H2 : _} (hJ : ∀ s ∈ Ioo 0 h, P2.mem (z2 s) J)
    (hX : P2.mem (z 0) X) (hA : P2.mem (z1 0) A)
    (hH : IV.mem h H) (hH2 : IV.mem (h ^ 2 / 2) H2) :
    P2.mem (z h) ((X.add (A.smul H)).add (J.smul H2)) := by
  obtain ⟨c1, hc1, e1⟩ := taylor2_mem hh (fun s hs => hasDerivAt_re (d0 s hs))
    (fun s hs => hasDerivAt_re (d1 s hs)) (J := J.x) (fun s hs => (hJ s hs).1)
  obtain ⟨c2, hc2, e2⟩ := taylor2_mem hh (fun s hs => hasDerivAt_im (d0 s hs))
    (fun s hs => hasDerivAt_im (d1 s hs)) (J := J.y) (fun s hs => (hJ s hs).2)
  constructor
  · show IV.mem (z h).re ((X.x.add (H.mul A.x)).add (H2.mul J.x))
    rw [e1]; exact IV.add_mem (IV.add_mem hX.1 (IV.mul_mem hH hA.1)) (IV.mul_mem hH2 hc1)
  · show IV.mem (z h).im ((X.y.add (H.mul A.y)).add (H2.mul J.y))
    rw [e2]; exact IV.add_mem (IV.add_mem hX.2 (IV.mul_mem hH hA.2)) (IV.mul_mem hH2 hc2)

/-! ### strict membership and openness -/

def P2.smem (z : ℂ) (p : P2) : Prop := IV.smem z.re p.x ∧ IV.smem z.im p.y

def St.smem (x : PS) (B : St) : Prop :=
  P2.smem (x.1 0) B.q0 ∧ P2.smem (x.1 1) B.q1 ∧ P2.smem (x.1 2) B.q2 ∧
  P2.smem (x.2 0) B.v0 ∧ P2.smem (x.2 1) B.v1 ∧ P2.smem (x.2 2) B.v2

lemma P2.smem_of_inside {z : ℂ} {a b : P2} (h : a.inside b = true) (hz : P2.mem z a) :
    P2.smem z b := by
  unfold P2.inside at h; simp only [Bool.and_eq_true] at h
  exact ⟨IV.smem_of_inside h.1 hz.1, IV.smem_of_inside h.2 hz.2⟩

lemma St.smem_of_inside {x : PS} {a b : St} (h : a.inside b = true) (hx : St.mem x a) :
    St.smem x b := by
  unfold St.inside at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨m0, m1, m2, m3, m4, m5⟩ := hx
  exact ⟨P2.smem_of_inside h0 m0, P2.smem_of_inside h1 m1, P2.smem_of_inside h2 m2,
    P2.smem_of_inside h3 m3, P2.smem_of_inside h4 m4, P2.smem_of_inside h5 m5⟩

lemma St.mem_of_smem {x : PS} {B : St} (h : St.smem x B) : St.mem x B := by
  obtain ⟨m0, m1, m2, m3, m4, m5⟩ := h
  exact ⟨⟨IV.mem_of_smem m0.1, IV.mem_of_smem m0.2⟩, ⟨IV.mem_of_smem m1.1, IV.mem_of_smem m1.2⟩,
    ⟨IV.mem_of_smem m2.1, IV.mem_of_smem m2.2⟩, ⟨IV.mem_of_smem m3.1, IV.mem_of_smem m3.2⟩,
    ⟨IV.mem_of_smem m4.1, IV.mem_of_smem m4.2⟩, ⟨IV.mem_of_smem m5.1, IV.mem_of_smem m5.2⟩⟩

lemma isOpen_smem_c (f : PS → ℝ) (hf : Continuous f) (a : IV) :
    IsOpen {x : PS | IV.smem (f x) a} :=
  (isOpen_lt continuous_const hf).inter (isOpen_lt hf continuous_const)

lemma isOpen_P2smem (g : PS → ℂ) (hg : Continuous g) (p : P2) :
    IsOpen {x : PS | P2.smem (g x) p} :=
  (isOpen_smem_c _ (Complex.continuous_re.comp hg) p.x).inter
    (isOpen_smem_c _ (Complex.continuous_im.comp hg) p.y)

lemma isOpen_St_smem (B : St) : IsOpen {x : PS | St.smem x B} := by
  have c1 : ∀ i : Fin 3, Continuous fun x : PS => x.1 i := fun i =>
    (continuous_apply i).comp continuous_fst
  have c2 : ∀ i : Fin 3, Continuous fun x : PS => x.2 i := fun i =>
    (continuous_apply i).comp continuous_snd
  exact (isOpen_P2smem _ (c1 0) _).inter ((isOpen_P2smem _ (c1 1) _).inter
    ((isOpen_P2smem _ (c1 2) _).inter ((isOpen_P2smem _ (c2 0) _).inter
    ((isOpen_P2smem _ (c2 1) _).inter (isOpen_P2smem _ (c2 2) _)))))

/-! ### findBox -/

lemma findBox_spec {n : Nat} {h0 : IV} {x B0 B : St} (h : findBox n h0 x B0 = some B) :
    okSt B = true ∧ x.inside B = true ∧ (picard h0 x B).inside B = true := by
  induction n generalizing B0 with
  | zero => simp [findBox] at h
  | succ k ih =>
    unfold findBox at h
    split_ifs at h with hc
    · simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hc
      exact ⟨hc.1.1, hc.1.2, hc.2⟩
    · exact ih h

/-! ### the step -/

structure HDok (d : HD) (h : ℝ) : Prop where
  hh : IV.mem h d.h
  h2 : IV.mem (h ^ 2 / 2) d.h2
  h3 : IV.mem (h ^ 3 / 6) d.h3
  h0 : ∀ s ∈ Icc 0 h, IV.mem s d.h0

section
variable {α : ℝ → PS} {a b : ℝ} (hα : ∀ t ∈ Ioo a b, HasDerivAt α (FR (1 / 2) (α t)) t)
include hα

lemma dpos {t : ℝ} (ht : t ∈ Ioo a b) (i : Fin 3) :
    HasDerivAt (fun s => (α s).1 i) ((α t).2 i) t :=
  hasDerivAt_pi.mp (hα t ht).fst i

lemma dvel {t : ℝ} (ht : t ∈ Ioo a b) (i : Fin 3) :
    HasDerivAt (fun s => (α s).2 i) (accelR (1 / 2) (α t).1 i) t :=
  hasDerivAt_pi.mp (hα t ht).snd i

lemma dposv {t : ℝ} (ht : t ∈ Ioo a b) :
    HasDerivAt (fun s => (α s).1) ((α t).2) t := (hα t ht).fst

theorem apriori {t h : ℝ} (hh : 0 < h) (hab : Icc t (t + h) ⊆ Ioo a b) {d : HD} (hd : HDok d h)
    {X B : St} (hB : findBox 30 d.h0 X (X.map (fun p => p.infl (2 ^ 40))) = some B)
    (hx : St.mem (α t) X) : ∀ s ∈ Icc 0 h, St.smem (α (t + s)) B := by
  obtain ⟨hok, hin, hpic⟩ := findBox_spec hB
  have hdom : ∀ s ∈ Icc 0 h, t + s ∈ Ioo a b := fun s hs => hab ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hc : ContinuousOn (fun s => α (t + s)) (Icc 0 h) := fun s hs =>
    ((hα _ (hdom s hs)).continuousAt.comp (continuous_const_add t).continuousAt).continuousWithinAt
  refine first_exit' (γ := fun s => α (t + s)) (U := {x | St.smem x B}) (isOpen_St_smem B) hc
    (by simpa using St.smem_of_inside hin hx) ?_
  intro s hs hprev
  have hsep : ∀ r ∈ Ioo 0 s, Sep (1 / 2) (α (t + r)).1 := fun r hr =>
    okSt_Sep (St.mem_of_smem (hprev r hr)) hok
  have hmB : ∀ r ∈ Ioo 0 s, St.mem (α (t + r)) B := fun r hr => St.mem_of_smem (hprev r hr)
  have hdom' : ∀ r ∈ Icc 0 s, t + r ∈ Ioo a b := fun r hr => hdom r ⟨hr.1, hr.2.trans hs.2⟩
  have hsH := hd.h0 s ⟨hs.1.le, hs.2⟩
  have P : ∀ i, (∀ r ∈ Ioo 0 s, P2.mem ((α (t + r)).2 i) (B.v0)) ∨ True := fun _ => Or.inr trivial
  have pos : ∀ i : Fin 3, ∀ r ∈ Icc 0 s,
      HasDerivAt (fun u => (α (t + u)).1 i) ((α (t + r)).2 i) r := fun i r hr =>
    (dpos hα (hdom' r hr) i).comp_const_add t r
  have vel : ∀ i : Fin 3, ∀ r ∈ Ioo 0 s,
      HasDerivAt (fun u => (α (t + u)).2 i) (accel (α (t + r)).1 i) r := fun i r hr => by
    have := (dvel hα (hdom' r (Ioo_subset_Icc_self hr)) i).comp_const_add t r
    rwa [accelR_eq (hsep r hr) (by norm_num)] at this
  have vel' : ∀ i : Fin 3, ∀ r ∈ Icc 0 s,
      HasDerivAt (fun u => (α (t + u)).2 i) (accelR (1/2) (α (t + r)).1 i) r := fun i r hr =>
    (dvel hα (hdom' r hr) i).comp_const_add t r
  -- velocities: derivative values in acc(B) on the open interval
  have va : ∀ i : Fin 3, ∀ r ∈ Ioo 0 s, accelR (1/2) (α (t + r)).1 i = accel (α (t + r)).1 i :=
    fun i r hr => by rw [accelR_eq (hsep r hr) (by norm_num)]
  have m : St.mem (α (t + s)) (picard d.h0 X B) := by
    obtain ⟨x0, x1, x2, x3, x4, x5⟩ := hx
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact p2_mvt (z := fun u => (α (t + u)).1 0) hs.1 (pos 0) (by simpa using x0)
        (fun r hr => (hmB r hr).2.2.2.1) hsH
    · exact p2_mvt (z := fun u => (α (t + u)).1 1) hs.1 (pos 1) (by simpa using x1)
        (fun r hr => (hmB r hr).2.2.2.2.1) hsH
    · exact p2_mvt (z := fun u => (α (t + u)).1 2) hs.1 (pos 2) (by simpa using x2)
        (fun r hr => (hmB r hr).2.2.2.2.2) hsH
    · exact p2_mvt (z := fun u => (α (t + u)).2 0) hs.1 (vel' 0) (by simpa using x3)
        (fun r hr => by rw [va 0 r hr]; exact (acc_mem (hmB r hr) hok).1) hsH
    · exact p2_mvt (z := fun u => (α (t + u)).2 1) hs.1 (vel' 1) (by simpa using x4)
        (fun r hr => by rw [va 1 r hr]; exact (acc_mem (hmB r hr) hok).2.1) hsH
    · exact p2_mvt (z := fun u => (α (t + u)).2 2) hs.1 (vel' 2) (by simpa using x5)
        (fun r hr => by rw [va 2 r hr]; exact (acc_mem (hmB r hr) hok).2.2) hsH
  exact St.smem_of_inside hpic m

theorem step_sound {t h : ℝ} (hh : 0 < h) (hab : Icc t (t + h) ⊆ Ioo a b) {d : HD} (hd : HDok d h)
    {chk : St → Bool} {X B Y : St} (hs : step d chk X = some (B, Y)) (hx : St.mem (α t) X) :
    chk B = true ∧ okSt B = true ∧ (∀ s ∈ Icc 0 h, St.mem (α (t + s)) B) ∧ St.mem (α (t + h)) Y := by
  unfold step at hs
  split at hs
  · simp at hs
  · rename_i B' hB
    split_ifs at hs with hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hs
    obtain ⟨rfl, rfl⟩ := hs
    simp only [Bool.and_eq_true] at hc
    obtain ⟨hokX, hchk⟩ := hc
    have hokB := (findBox_spec hB).1
    have hin : ∀ s ∈ Icc 0 h, St.mem (α (t + s)) B' := fun s hs =>
      St.mem_of_smem (apriori hα hh hab hd hB hx s hs)
    refine ⟨hchk, hokB, hin, ?_⟩
    have hdom : ∀ s ∈ Icc 0 h, t + s ∈ Ioo a b := fun s hs =>
      hab ⟨by linarith [hs.1], by linarith [hs.2]⟩
    have hsep : ∀ s ∈ Icc 0 h, Sep (1 / 2) (α (t + s)).1 := fun s hs => okSt_Sep (hin s hs) hokB
    have pos : ∀ i : Fin 3, ∀ r ∈ Icc 0 h,
        HasDerivAt (fun u => (α (t + u)).1 i) ((α (t + r)).2 i) r := fun i r hr =>
      (dpos hα (hdom r hr) i).comp_const_add t r
    have vel : ∀ i : Fin 3, ∀ r ∈ Icc 0 h,
        HasDerivAt (fun u => (α (t + u)).2 i) (accel (α (t + r)).1 i) r := fun i r hr => by
      have := (dvel hα (hdom r hr) i).comp_const_add t r
      rwa [accelR_eq (hsep r hr) (by norm_num)] at this
    have jrk : ∀ i : Fin 3, ∀ r ∈ Icc 0 h,
        HasDerivAt (fun u => accel (α (t + u)).1 i) (jerk (α (t + r)).1 (α (t + r)).2 i) r :=
      fun i r hr => by
        have hg : HasDerivAt (fun u => (α (t + u)).1) ((α (t + r)).2) r :=
          (dposv hα (hdom r hr)).comp_const_add t r
        have hns : ∀ i j, i ≠ j → (α (t + r)).1 i ≠ (α (t + r)).1 j := by
          intro i j hij heq
          have := okSt_sep (hin r hr) hokB i j hij
          rw [heq, sub_self, norm_zero] at this; linarith
        exact hasDerivAt_accel (γ := fun u => (α (t + u)).1) hg hns i
    have hJ := fun r (hr : r ∈ Ioo 0 h) => jrk_mem (hin r (Ioo_subset_Icc_self hr)) hokB
    have hA := acc_mem hx hokX
    obtain ⟨x0, x1, x2, x3, x4, x5⟩ := hx
    have e0 : ∀ i, (α (t + 0)).1 i = (α t).1 i := fun i => by simp
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact p2_taylor3 (z := fun u => (α (t + u)).1 0) hh (pos 0) (vel 0) (jrk 0)
        (fun r hr => (hJ r hr).1) (by simpa using x0) (by simpa using x3) (by simpa using hA.1)
        hd.hh hd.h2 hd.h3
    · exact p2_taylor3 (z := fun u => (α (t + u)).1 1) hh (pos 1) (vel 1) (jrk 1)
        (fun r hr => (hJ r hr).2.1) (by simpa using x1) (by simpa using x4) (by simpa using hA.2.1)
        hd.hh hd.h2 hd.h3
    · exact p2_taylor3 (z := fun u => (α (t + u)).1 2) hh (pos 2) (vel 2) (jrk 2)
        (fun r hr => (hJ r hr).2.2) (by simpa using x2) (by simpa using x5) (by simpa using hA.2.2)
        hd.hh hd.h2 hd.h3
    · exact p2_taylor2 (z := fun u => (α (t + u)).2 0) hh (vel 0) (jrk 0)
        (fun r hr => (hJ r hr).1) (by simpa using x3) (by simpa using hA.1) hd.hh hd.h2
    · exact p2_taylor2 (z := fun u => (α (t + u)).2 1) hh (vel 1) (jrk 1)
        (fun r hr => (hJ r hr).2.1) (by simpa using x4) (by simpa using hA.2.1) hd.hh hd.h2
    · exact p2_taylor2 (z := fun u => (α (t + u)).2 2) hh (vel 2) (jrk 2)
        (fun r hr => (hJ r hr).2.2) (by simpa using x5) (by simpa using hA.2.2) hd.hh hd.h2

theorem run_sound {h : ℝ} (hh : 0 < h) {d : HD} (hd : HDok d h) {chk : St → Bool} :
    ∀ (n : ℕ) {t0 : ℝ} {X Y : St}, Icc t0 (t0 + n * h) ⊆ Ioo a b → run d chk n X = some Y →
      St.mem (α t0) X →
      St.mem (α (t0 + n * h)) Y ∧
        (0 < n → ∀ s ∈ Icc t0 (t0 + n * h), ∃ B, chk B = true ∧ okSt B = true ∧ St.mem (α s) B) := by
  intro n
  induction n with
  | zero =>
    intro t0 X Y _ hr hx
    simp only [run, Option.some.injEq] at hr
    subst hr
    exact ⟨by simpa using hx, fun h0 => absurd h0 (lt_irrefl 0)⟩
  | succ k ih =>
    intro t0 X Y hab hr hx
    unfold run at hr
    split at hr
    · simp at hr
    · rename_i B Y1 hstep
      have hab1 : Icc t0 (t0 + h) ⊆ Ioo a b := fun s hs =>
        hab ⟨hs.1, by push_cast at *; nlinarith [hs.2, (Nat.cast_nonneg k : (0:ℝ) ≤ k)]⟩
      obtain ⟨hchk, hokB, hin, hy⟩ := step_sound hα hh hab1 hd hstep hx
      have hab2 : Icc (t0 + h) (t0 + h + k * h) ⊆ Ioo a b := fun s hs =>
        hab ⟨by linarith [hs.1], by push_cast; linarith [hs.2]⟩
      obtain ⟨hY, hall⟩ := ih hab2 hr hy
      refine ⟨by push_cast; convert hY using 2; ring, fun _ s hs => ?_⟩
      rcases le_total s (t0 + h) with h1 | h1
      · refine ⟨B, hchk, hokB, ?_⟩
        have := hin (s - t0) ⟨by linarith [hs.1], by linarith⟩
        simpa using this
      · rcases Nat.eq_zero_or_pos k with hk | hk
        · subst hk; refine ⟨B, hchk, hokB, ?_⟩
          have hs2 : s ≤ t0 + h := by push_cast at hs; linarith [hs.2]
          have := hin (s - t0) ⟨by linarith [hs.1], by linarith⟩
          simpa using this
        · exact hall hk s ⟨h1, by push_cast at hs; linarith [hs.2]⟩

end

end Fig8C

-- ===== SecS =====

open ComplexConjugate Set Figure8

namespace Fig8C

section
variable {w : Fin 4 → ℝ}

def PR.mem (z : ℂ) (P : PR) (w : Fin 4 → ℝ) : Prop := Row.mem z.re P.x w ∧ Row.mem z.im P.y w

lemma PR.add_mem {z z' : ℂ} {a b : PR} (h : PR.mem z a w) (h' : PR.mem z' b w) :
    PR.mem (z + z') (a.add b) w := ⟨by simpa [PR.add] using Row.add_mem h.1 h'.1, by simpa [PR.add] using Row.add_mem h.2 h'.2⟩
lemma PR.sub_mem {z z' : ℂ} {a b : PR} (h : PR.mem z a w) (h' : PR.mem z' b w) :
    PR.mem (z - z') (a.sub b) w := ⟨by simpa [PR.sub] using Row.sub_mem h.1 h'.1, by simpa [PR.sub] using Row.sub_mem h.2 h'.2⟩
lemma PR.neg_mem {z : ℂ} {a : PR} (h : PR.mem z a w) : PR.mem (-z) a.neg w :=
  ⟨by simpa [PR.neg] using Row.neg_mem h.1, by simpa [PR.neg] using Row.neg_mem h.2⟩
lemma PR.smul_mem {c : ℝ} {z : ℂ} {C : IV} {a : PR} (hc : IV.mem c C) (h : PR.mem z a w) :
    PR.mem ((c : ℂ) * z) (a.smul C) w :=
  ⟨by simpa [PR.smul] using Row.smul_mem hc h.1, by simpa [PR.smul] using Row.smul_mem hc h.2⟩

lemma taylor2_exists {f f1 f2 : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (d0 : ∀ s ∈ Icc 0 h, HasDerivAt f (f1 s) s) (d1 : ∀ s ∈ Icc 0 h, HasDerivAt f1 (f2 s) s)
    {L U : ℝ} (hb : ∀ s ∈ Ioo 0 h, L ≤ f2 s ∧ f2 s ≤ U) :
    ∃ c, L ≤ c ∧ c ≤ U ∧ f h = f 0 + h * f1 0 + h ^ 2 / 2 * c := by
  have hu := taylor2_le hh.le d0 d1 (K := U) fun s hs => (hb s hs).2
  have hl := taylor2_le hh.le (neg_derivs d0) (neg_derivs d1) (K := -L)
    fun s hs => by have := (hb s hs).1; simp; linarith
  have hp : 0 < h ^ 2 / 2 := by positivity
  refine ⟨(f h - f 0 - h * f1 0) / (h ^ 2 / 2), ?_, ?_, by field_simp; ring⟩
  · rw [le_div_iff₀ hp]; simp at hl; nlinarith
  · rw [div_le_iff₀ hp]; nlinarith

lemma row_taylor2 {f f1 f2 : ℝ → ℝ} {h : ℝ} (hh : 0 < h)
    (d0 : ∀ s ∈ Icc 0 h, HasDerivAt f (f1 s) s) (d1 : ∀ s ∈ Icc 0 h, HasDerivAt f1 (f2 s) s)
    {J : Row} (hJ : ∀ s ∈ Ioo 0 h, Row.mem (f2 s) J w) :
    ∃ c, Row.mem c J w ∧ f h = f 0 + h * f1 0 + h ^ 2 / 2 * c := by
  obtain ⟨c, h1, h2, e⟩ := taylor2_exists hh d0 d1 (L := Lb J w) (U := Ub J w)
    fun s hs => Row.bounds (hJ s hs)
  exact ⟨c, Row.mem_of_bounds (hJ (h / 2) ⟨by linarith, by linarith⟩) h1 h2, e⟩

lemma pr_mvt {z z' : ℝ → ℂ} {s : ℝ} (hs : 0 < s) (hd : ∀ r ∈ Icc 0 s, HasDerivAt z (z' r) r)
    {X G : PR} {H0 : IV} (h0 : PR.mem (z 0) X w) (hG : ∀ r ∈ Ioo 0 s, PR.mem (z' r) G w)
    (hsH : IV.mem s H0) : PR.mem (z s) (X.add (G.smul H0)) w := by
  obtain ⟨c1, hc1, e1⟩ := mvt1 hs (fun r hr => hasDerivAt_re (hd r hr))
  obtain ⟨c2, hc2, e2⟩ := mvt1 hs (fun r hr => hasDerivAt_im (hd r hr))
  constructor
  · show Row.mem (z s).re (X.x.add (G.x.smul H0)) w
    rw [e1]; exact Row.add_mem h0.1 (Row.smul_mem hsH (hG c1 hc1).1)
  · show Row.mem (z s).im (X.y.add (G.y.smul H0)) w
    rw [e2]; exact Row.add_mem h0.2 (Row.smul_mem hsH (hG c2 hc2).2)

lemma pr_taylor2 {z z1 z2 : ℝ → ℂ} {h : ℝ} (hh : 0 < h)
    (d0 : ∀ s ∈ Icc 0 h, HasDerivAt z (z1 s) s) (d1 : ∀ s ∈ Icc 0 h, HasDerivAt z1 (z2 s) s)
    {X V J : PR} {H H2 : IV} (hJ : ∀ s ∈ Ioo 0 h, PR.mem (z2 s) J w)
    (hX : PR.mem (z 0) X w) (hV : PR.mem (z1 0) V w) (hH : IV.mem h H) (hH2 : IV.mem (h ^ 2 / 2) H2) :
    PR.mem (z h) ((X.add (V.smul H)).add (J.smul H2)) w := by
  obtain ⟨c1, hc1, e1⟩ := row_taylor2 hh (fun s hs => hasDerivAt_re (d0 s hs))
    (fun s hs => hasDerivAt_re (d1 s hs)) (J := J.x) (fun s hs => (hJ s hs).1)
  obtain ⟨c2, hc2, e2⟩ := row_taylor2 hh (fun s hs => hasDerivAt_im (d0 s hs))
    (fun s hs => hasDerivAt_im (d1 s hs)) (J := J.y) (fun s hs => (hJ s hs).2)
  constructor
  · show Row.mem (z h).re ((X.x.add (V.x.smul H)).add (J.x.smul H2)) w
    rw [e1]; exact Row.add_mem (Row.add_mem hX.1 (Row.smul_mem hH hV.1)) (Row.smul_mem hH2 hc1)
  · show Row.mem (z h).im ((X.y.add (V.y.smul H)).add (J.y.smul H2)) w
    rw [e2]; exact Row.add_mem (Row.add_mem hX.2 (Row.smul_mem hH hV.2)) (Row.smul_mem hH2 hc2)

/-! ### the force-derivative block -/

noncomputable def bb11 (z : ℂ) : ℝ :=
  (‖z‖ ^ 3)⁻¹ - 3 * z.re ^ 2 * ((‖z‖ ^ 3)⁻¹ * (z.re ^ 2 + z.im ^ 2)⁻¹)
noncomputable def bb12 (z : ℂ) : ℝ :=
  -(3 * (z.re * z.im) * ((‖z‖ ^ 3)⁻¹ * (z.re ^ 2 + z.im ^ 2)⁻¹))
noncomputable def bb22 (z : ℂ) : ℝ :=
  (‖z‖ ^ 3)⁻¹ - 3 * z.im ^ 2 * ((‖z‖ ^ 3)⁻¹ * (z.re ^ 2 + z.im ^ 2)⁻¹)

lemma blk_mem {z : ℂ} {d : P2} (hz : P2.mem z d) (h : pairOK d = true) :
    IV.mem (bb11 z) (blk d).b11 ∧ IV.mem (bb12 z) (blk d).b12 ∧ IV.mem (bb22 z) (blk d).b22 := by
  obtain ⟨-, h3, h2⟩ := pairOK_spec hz h
  have hri := IV.inv_mem (r3_mem hz) h3
  have hr2i := IV.inv_mem (r2_mem hz) h2
  have h5 := IV.mul_mem hri hr2i
  have h3m : IV.mem 3 three := by unfold three IV.mem toR S; norm_num
  exact ⟨IV.sub_mem hri (IV.mul_mem (IV.mul_mem h3m (IV.sq_mem hz.1)) h5),
    IV.neg_mem (IV.mul_mem (IV.mul_mem h3m (IV.mul_mem hz.1 hz.2)) h5),
    IV.sub_mem hri (IV.mul_mem (IV.mul_mem h3m (IV.sq_mem hz.2)) h5)⟩

lemma jf_blk (z e : ℂ) :
    (jf z e).re = bb11 z * e.re + bb12 z * e.im ∧ (jf z e).im = bb12 z * e.re + bb22 z * e.im := by
  have k : (z.re ^ 2 + z.im ^ 2)⁻¹ = (‖z‖ ^ 2)⁻¹ := by rw [norm_sq']
  have hz5 : (‖z‖ ^ 5)⁻¹ = (‖z‖ ^ 3)⁻¹ * (‖z‖ ^ 2)⁻¹ := by rw [← mul_inv, ← pow_add]
  unfold jf bb11 bb12 bb22
  rw [k]
  constructor
  · rw [Complex.sub_re, Complex.div_ofReal_re, Complex.re_mul_ofReal, div_eq_mul_inv,
      div_eq_mul_inv, hz5]; ring
  · rw [Complex.sub_im, Complex.div_ofReal_im, Complex.im_mul_ofReal, div_eq_mul_inv,
      div_eq_mul_inv, hz5]; ring

lemma IV.conv_mem {a b u : ℝ} {I : IV} (ha : IV.mem a I) (hb : IV.mem b I) (hu : u ∈ Icc (0:ℝ) 1) :
    IV.mem (a + u * (b - a)) I := by
  obtain ⟨h1, h2⟩ := ha; obtain ⟨h3, h4⟩ := hb; obtain ⟨u0, u1⟩ := hu
  constructor <;> nlinarith

/-- secant lemma for one pair: `f d - f d' = Df(ξ)(d - d')` with `Df(ξ)` in the block box -/
theorem pair_sec {d d' : ℂ} {D : P2} {Dr : PR} (hd : P2.mem d D) (hd' : P2.mem d' D)
    (hD : pairOK D = true) (hΔ : PR.mem (d - d') Dr w) :
    PR.mem (d / ((‖d‖ ^ 3 : ℝ) : ℂ) - d' / ((‖d'‖ ^ 3 : ℝ) : ℂ)) (bapp (blk D) Dr) w := by
  set p : ℝ → ℂ := fun u => d' + (u : ℂ) * (d - d')
  have hp : ∀ u, HasDerivAt p (d - d') u := fun u => by
    have := ((hasDerivAt_id u).ofReal_comp.mul_const (d - d')).const_add d'
    simpa [p] using this
  have hpm : ∀ u ∈ Icc (0:ℝ) 1, P2.mem (p u) D := fun u hu => by
    constructor
    · have := IV.conv_mem hd'.1 hd.1 hu; simpa [p] using this
    · have := IV.conv_mem hd'.2 hd.2 hu; simpa [p] using this
  have hp0 : ∀ u ∈ Icc (0:ℝ) 1, p u ≠ 0 := fun u hu h0 => by
    have := (pairOK_spec (hpm u hu) hD).1; rw [h0, norm_zero] at this; linarith
  have hg : ∀ u ∈ Icc (0:ℝ) 1, HasDerivAt (fun u => p u / ((‖p u‖ ^ 3 : ℝ) : ℂ))
      (jf (p u) (d - d')) u := fun u hu => hasDerivAt_force (hp u) (hp0 u hu)
  obtain ⟨c1, hc1, e1⟩ := mvt1 one_pos (fun u hu => hasDerivAt_re (hg u hu))
  obtain ⟨c2, hc2, e2⟩ := mvt1 one_pos (fun u hu => hasDerivAt_im (hg u hu))
  have p1 : p 1 = d := by simp [p]
  have p0 : p 0 = d' := by simp [p]
  simp only [p1, p0, one_mul] at e1 e2
  obtain ⟨b1, b2, b3⟩ := blk_mem (hpm c1 (Ioo_subset_Icc_self hc1)) hD
  obtain ⟨b1', b2', b3'⟩ := blk_mem (hpm c2 (Ioo_subset_Icc_self hc2)) hD
  constructor
  · show Row.mem _ ((Dr.x.smul (blk D).b11).add (Dr.y.smul (blk D).b12)) w
    rw [Complex.sub_re, e1, (jf_blk _ _).1]
    simp only [add_sub_cancel_left]
    exact Row.add_mem (Row.smul_mem b1 hΔ.1) (Row.smul_mem b2 hΔ.2)
  · show Row.mem _ ((Dr.x.smul (blk D).b12).add (Dr.y.smul (blk D).b22)) w
    rw [Complex.sub_im, e2, (jf_blk _ _).2]
    simp only [add_sub_cancel_left]
    exact Row.add_mem (Row.smul_mem b2' hΔ.1) (Row.smul_mem b3' hΔ.2)

end

end Fig8C

-- ===== SecS2 =====

open ComplexConjugate Set Figure8

namespace Fig8C

section
variable {w : Fin 4 → ℝ}

def Qmem (q : Fin 3 → ℂ) (B : St) : Prop :=
  P2.mem (q 0) B.q0 ∧ P2.mem (q 1) B.q1 ∧ P2.mem (q 2) B.q2

lemma Qmem_of {x : PS} {B : St} (h : St.mem x B) : Qmem x.1 B := ⟨h.1, h.2.1, h.2.2.1⟩

lemma okSt_pairs {B : St} (h : okSt B = true) :
    pairOK (B.q1.sub B.q0) = true ∧ pairOK (B.q2.sub B.q0) = true ∧ pairOK (B.q2.sub B.q1) = true := by
  unfold okSt at h; simp only [Bool.and_eq_true] at h; exact ⟨h.1.1, h.1.2, h.2⟩

theorem AT_mem {q q' : Fin 3 → ℂ} {B : St} {T : SM} (hq : Qmem q B) (hq' : Qmem q' B)
    (hok : okSt B = true) (h0 : PR.mem (q 0 - q' 0) T.q0 w) (h1 : PR.mem (q 1 - q' 1) T.q1 w)
    (h2 : PR.mem (q 2 - q' 2) T.q2 w) :
    PR.mem (accel q 0 - accel q' 0) (AT0 B T) w ∧ PR.mem (accel q 1 - accel q' 1) (AT1 B T) w ∧
      PR.mem (accel q 2 - accel q' 2) (AT2 B T) w := by
  obtain ⟨k1, k2, k3⟩ := okSt_pairs hok
  obtain ⟨m0, m1, m2⟩ := hq
  obtain ⟨n0, n1, n2⟩ := hq'
  have e10 : (q 1 - q 0) - (q' 1 - q' 0) = (q 1 - q' 1) - (q 0 - q' 0) := by ring
  have e20 : (q 2 - q 0) - (q' 2 - q' 0) = (q 2 - q' 2) - (q 0 - q' 0) := by ring
  have e21 : (q 2 - q 1) - (q' 2 - q' 1) = (q 2 - q' 2) - (q 1 - q' 1) := by ring
  have P01 := pair_sec (P2.sub_mem m1 m0) (P2.sub_mem n1 n0) k1
    (by rw [e10]; exact PR.sub_mem h1 h0)
  have P02 := pair_sec (P2.sub_mem m2 m0) (P2.sub_mem n2 n0) k2
    (by rw [e20]; exact PR.sub_mem h2 h0)
  have P12 := pair_sec (P2.sub_mem m2 m1) (P2.sub_mem n2 n1) k3
    (by rw [e21]; exact PR.sub_mem h2 h1)
  refine ⟨?_, ?_, ?_⟩
  · rw [accel_0, accel_0]
    have := PR.add_mem P01 P02
    convert this using 1
    · ring
    · rfl
  · rw [accel_1, accel_1]
    have := PR.sub_mem P12 P01
    convert this using 1
    · ring
    · rfl
  · rw [accel_2, accel_2]
    have := PR.neg_mem (PR.add_mem P02 P12)
    convert this using 1
    · ring
    · rfl

/-- the difference of two states lies in the secant matrix applied to `w` -/
def SMm (x y : PS) (N : SM) (w : Fin 4 → ℝ) : Prop :=
  PR.mem (x.1 0 - y.1 0) N.q0 w ∧ PR.mem (x.1 1 - y.1 1) N.q1 w ∧ PR.mem (x.1 2 - y.1 2) N.q2 w ∧
  PR.mem (x.2 0 - y.2 0) N.v0 w ∧ PR.mem (x.2 1 - y.2 1) N.v1 w ∧ PR.mem (x.2 2 - y.2 2) N.v2 w

def PR.smem (z : ℂ) (P : PR) (w : Fin 4 → ℝ) : Prop := Row.smem z.re P.x w ∧ Row.smem z.im P.y w

def SMs (x y : PS) (N : SM) (w : Fin 4 → ℝ) : Prop :=
  PR.smem (x.1 0 - y.1 0) N.q0 w ∧ PR.smem (x.1 1 - y.1 1) N.q1 w ∧ PR.smem (x.1 2 - y.1 2) N.q2 w ∧
  PR.smem (x.2 0 - y.2 0) N.v0 w ∧ PR.smem (x.2 1 - y.2 1) N.v1 w ∧ PR.smem (x.2 2 - y.2 2) N.v2 w

lemma PR.smem_of_inside {z : ℂ} {a b : PR} (h : a.inside b = true) (hz : PR.mem z a w) (hw : w ≠ 0) :
    PR.smem z b w := by
  unfold PR.inside at h; simp only [Bool.and_eq_true] at h
  exact ⟨Row.smem_of_inside h.1 hz.1 hw, Row.smem_of_inside h.2 hz.2 hw⟩

lemma PR.mem_of_smem {z : ℂ} {a : PR} (h : PR.smem z a w) (hne : a.ne = true) : PR.mem z a w := by
  unfold PR.ne at hne; simp only [Bool.and_eq_true] at hne
  exact ⟨Row.mem_of_smem h.1 hne.1, Row.mem_of_smem h.2 hne.2⟩

lemma SMs_of_inside {x y : PS} {a b : SM} (h : a.inside b = true) (hx : SMm x y a w) (hw : w ≠ 0) :
    SMs x y b w := by
  unfold SM.inside at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := h
  obtain ⟨m0, m1, m2, m3, m4, m5⟩ := hx
  exact ⟨PR.smem_of_inside h0 m0 hw, PR.smem_of_inside h1 m1 hw, PR.smem_of_inside h2 m2 hw,
    PR.smem_of_inside h3 m3 hw, PR.smem_of_inside h4 m4 hw, PR.smem_of_inside h5 m5 hw⟩

lemma SMm_of_SMs {x y : PS} {a : SM} (h : SMs x y a w) (hne : a.ne = true) : SMm x y a w := by
  unfold SM.ne at hne; simp only [Bool.and_eq_true] at hne
  obtain ⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3⟩, h4⟩, h5⟩ := hne
  obtain ⟨m0, m1, m2, m3, m4, m5⟩ := h
  exact ⟨PR.mem_of_smem m0 h0, PR.mem_of_smem m1 h1, PR.mem_of_smem m2 h2,
    PR.mem_of_smem m3 h3, PR.mem_of_smem m4 h4, PR.mem_of_smem m5 h5⟩

lemma isOpen_Rsmem (f : PS → ℝ) (hf : Continuous f) (R : Row) :
    IsOpen {x : PS | Row.smem (f x) R w} :=
  (isOpen_lt continuous_const hf).inter (isOpen_lt hf continuous_const)

lemma isOpen_PRsmem (g : PS → ℂ) (hg : Continuous g) (p : PR) :
    IsOpen {x : PS | PR.smem (g x) p w} :=
  (isOpen_Rsmem _ (Complex.continuous_re.comp hg) p.x).inter
    (isOpen_Rsmem _ (Complex.continuous_im.comp hg) p.y)

lemma isOpen_SMs (y : PS) (N : SM) : IsOpen {x : PS | SMs x y N w} := by
  have c1 : ∀ i : Fin 3, Continuous fun x : PS => x.1 i - y.1 i := fun i =>
    ((continuous_apply i).comp continuous_fst).sub continuous_const
  have c2 : ∀ i : Fin 3, Continuous fun x : PS => x.2 i - y.2 i := fun i =>
    ((continuous_apply i).comp continuous_snd).sub continuous_const
  exact (isOpen_PRsmem _ (c1 0) _).inter ((isOpen_PRsmem _ (c1 1) _).inter
    ((isOpen_PRsmem _ (c1 2) _).inter ((isOpen_PRsmem _ (c2 0) _).inter
    ((isOpen_PRsmem _ (c2 1) _).inter (isOpen_PRsmem _ (c2 2) _)))))

lemma findT_spec {n : Nat} {h0 : IV} {B : St} {N T0 T : SM} (h : findT n h0 B N T0 = some T) :
    T.ne = true ∧ N.inside T = true ∧ (secPic h0 B N T).inside T = true := by
  induction n generalizing T0 with
  | zero => simp [findT] at h
  | succ k ih =>
    unfold findT at h
    split_ifs at h with hc
    · simp only [Option.some.injEq] at h
      subst h
      simp only [Bool.and_eq_true] at hc
      exact ⟨hc.1.1, hc.1.2, hc.2⟩
    · exact ih h

end

end Fig8C

-- ===== SecS3 =====

open ComplexConjugate Set Figure8

namespace Fig8C

section
variable {w : Fin 4 → ℝ}
variable {α β : ℝ → PS} {a b : ℝ} (hα : ∀ t ∈ Ioo a b, HasDerivAt α (FR (1 / 2) (α t)) t)
  (hβ : ∀ t ∈ Ioo a b, HasDerivAt β (FR (1 / 2) (β t)) t)
include hα hβ

theorem sec_step {t h : ℝ} (hh : 0 < h) (hab : Icc t (t + h) ⊆ Ioo a b) {d : HD} (hd : HDok d h)
    {h2I : IV} (hd2 : ∀ r ∈ Icc 0 h, IV.mem (r ^ 2 / 2) h2I) {B : St} {N T : SM}
    (hBa : ∀ s ∈ Icc 0 h, St.mem (α (t + s)) B) (hBb : ∀ s ∈ Icc 0 h, St.mem (β (t + s)) B)
    (hok : okSt B = true) (hT : findT 30 d.h0 B N (N.map (fun p => p.infl (2 ^ 40))) = some T)
    (hw : w ≠ 0) (hN : SMm (α t) (β t) N w) :
    SMm (α (t + h)) (β (t + h)) (nstepN d h2I B N T) w := by
  obtain ⟨hTne, hNT, hpic⟩ := findT_spec hT
  have hdom : ∀ s ∈ Icc 0 h, t + s ∈ Ioo a b := fun s hs =>
    hab ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsa : ∀ s ∈ Icc 0 h, Sep (1 / 2) (α (t + s)).1 := fun s hs => okSt_Sep (hBa s hs) hok
  have hsb : ∀ s ∈ Icc 0 h, Sep (1 / 2) (β (t + s)).1 := fun s hs => okSt_Sep (hBb s hs) hok
  -- derivatives of the differences
  have pos : ∀ i : Fin 3, ∀ r ∈ Icc 0 h, HasDerivAt (fun u => (α (t + u)).1 i - (β (t + u)).1 i)
      ((α (t + r)).2 i - (β (t + r)).2 i) r := fun i r hr =>
    ((dpos hα (hdom r hr) i).comp_const_add t r).sub ((dpos hβ (hdom r hr) i).comp_const_add t r)
  have vel : ∀ i : Fin 3, ∀ r ∈ Icc 0 h, HasDerivAt (fun u => (α (t + u)).2 i - (β (t + u)).2 i)
      (accel (α (t + r)).1 i - accel (β (t + r)).1 i) r := fun i r hr => by
    have := ((dvel hα (hdom r hr) i).comp_const_add t r).sub
      ((dvel hβ (hdom r hr) i).comp_const_add t r)
    rwa [accelR_eq (hsa r hr) (by norm_num), accelR_eq (hsb r hr) (by norm_num)] at this
  -- a priori enclosure in T
  have hap : ∀ s ∈ Icc 0 h, SMs (α (t + s)) (β (t + s)) T w := by
    have hc : ContinuousOn (fun s => α (t + s)) (Icc 0 h) := fun s hs =>
      ((hα _ (hdom s hs)).continuousAt.comp (continuous_const_add t).continuousAt).continuousWithinAt
    -- the set depends on β (t+s) too; work with the pair as a single path in PS × PS
    have key : ∀ s ∈ Icc 0 h, (fun s => (α (t + s), β (t + s))) s ∈
        {p : PS × PS | SMs p.1 p.2 T w} := by
      have hop : IsOpen {p : PS × PS | SMs p.1 p.2 T w} := by
        have c1 : ∀ i : Fin 3, Continuous fun p : PS × PS => p.1.1 i - p.2.1 i := fun i =>
          ((continuous_apply i).comp (continuous_fst.comp continuous_fst)).sub
            ((continuous_apply i).comp (continuous_fst.comp continuous_snd))
        have c2 : ∀ i : Fin 3, Continuous fun p : PS × PS => p.1.2 i - p.2.2 i := fun i =>
          ((continuous_apply i).comp (continuous_snd.comp continuous_fst)).sub
            ((continuous_apply i).comp (continuous_snd.comp continuous_snd))
        have o : ∀ (g : PS × PS → ℂ), Continuous g → ∀ P : PR, IsOpen {p : PS × PS | PR.smem (g p) P w} :=
          fun g hg P => ((isOpen_lt continuous_const (Complex.continuous_re.comp hg)).inter
            (isOpen_lt (Complex.continuous_re.comp hg) continuous_const)).inter
            ((isOpen_lt continuous_const (Complex.continuous_im.comp hg)).inter
            (isOpen_lt (Complex.continuous_im.comp hg) continuous_const))
        exact (o _ (c1 0) _).inter ((o _ (c1 1) _).inter ((o _ (c1 2) _).inter
          ((o _ (c2 0) _).inter ((o _ (c2 1) _).inter (o _ (c2 2) _)))))
      have hcb : ContinuousOn (fun s => β (t + s)) (Icc 0 h) := fun s hs =>
        ((hβ _ (hdom s hs)).continuousAt.comp (continuous_const_add t).continuousAt).continuousWithinAt
      refine first_exit' hop (hc.prodMk hcb) ?_ ?_
      · simpa using SMs_of_inside hNT hN hw
      · intro s hs hprev
        have hm : ∀ r ∈ Ioo 0 s, SMm (α (t + r)) (β (t + r)) T w := fun r hr =>
          SMm_of_SMs (hprev r hr) hTne
        have hsH := hd.h0 s ⟨hs.1.le, hs.2⟩
        have hsI : ∀ r ∈ Icc 0 s, r ∈ Icc 0 h := fun r hr => ⟨hr.1, hr.2.trans hs.2⟩
        have hA : ∀ r ∈ Ioo 0 s, _ := fun r hr =>
          AT_mem (Qmem_of (hBa r (hsI r (Ioo_subset_Icc_self hr))))
            (Qmem_of (hBb r (hsI r (Ioo_subset_Icc_self hr)))) hok (hm r hr).1 (hm r hr).2.1
            (hm r hr).2.2.1
        obtain ⟨x0, x1, x2, x3, x4, x5⟩ := hN
        have m : SMm (α (t + s)) (β (t + s)) (secPic d.h0 B N T) w := by
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
          · exact pr_mvt hs.1 (fun r hr => pos 0 r (hsI r hr)) (by simpa using x0)
              (fun r hr => (hm r hr).2.2.2.1) hsH
          · exact pr_mvt hs.1 (fun r hr => pos 1 r (hsI r hr)) (by simpa using x1)
              (fun r hr => (hm r hr).2.2.2.2.1) hsH
          · exact pr_mvt hs.1 (fun r hr => pos 2 r (hsI r hr)) (by simpa using x2)
              (fun r hr => (hm r hr).2.2.2.2.2) hsH
          · exact pr_mvt hs.1 (fun r hr => vel 0 r (hsI r hr)) (by simpa using x3)
              (fun r hr => (hA r hr).1) hsH
          · exact pr_mvt hs.1 (fun r hr => vel 1 r (hsI r hr)) (by simpa using x4)
              (fun r hr => (hA r hr).2.1) hsH
          · exact pr_mvt hs.1 (fun r hr => vel 2 r (hsI r hr)) (by simpa using x5)
              (fun r hr => (hA r hr).2.2) hsH
        exact SMs_of_inside hpic m hw
    exact fun s hs => key s hs
  have hmT : ∀ s ∈ Icc 0 h, SMm (α (t + s)) (β (t + s)) T w := fun s hs =>
    SMm_of_SMs (hap s hs) hTne
  have hA : ∀ r ∈ Ioo 0 h, _ := fun r hr =>
    AT_mem (Qmem_of (hBa r (Ioo_subset_Icc_self hr))) (Qmem_of (hBb r (Ioo_subset_Icc_self hr))) hok
      (hmT r (Ioo_subset_Icc_self hr)).1 (hmT r (Ioo_subset_Icc_self hr)).2.1
      (hmT r (Ioo_subset_Icc_self hr)).2.2.1
  obtain ⟨x0, x1, x2, x3, x4, x5⟩ := hN
  -- positions over the step lie in tq2
  have hU : ∀ r ∈ Ioo 0 h, ∀ i : Fin 3, PR.mem ((α (t + r)).1 i - (β (t + r)).1 i)
      (match i with | 0 => (tq2 d h2I B N T).q0 | 1 => (tq2 d h2I B N T).q1
                    | 2 => (tq2 d h2I B N T).q2) w := by
    intro r hr i
    have hsI : ∀ u ∈ Icc 0 r, u ∈ Icc 0 h := fun u hu => ⟨hu.1, hu.2.trans hr.2.le⟩
    have hr0 : r ∈ Icc 0 h := Ioo_subset_Icc_self hr
    have hA' : ∀ u ∈ Ioo 0 r, u ∈ Ioo 0 h := fun u hu => ⟨hu.1, hu.2.trans hr.2⟩
    fin_cases i
    · exact pr_taylor2 hr.1 (fun u hu => pos 0 u (hsI u hu)) (fun u hu => vel 0 u (hsI u hu))
        (fun u hu => (hA u (hA' u hu)).1) (by simpa using x0) (by simpa using x3)
        (hd.h0 r hr0) (hd2 r hr0)
    · exact pr_taylor2 hr.1 (fun u hu => pos 1 u (hsI u hu)) (fun u hu => vel 1 u (hsI u hu))
        (fun u hu => (hA u (hA' u hu)).2.1) (by simpa using x1) (by simpa using x4)
        (hd.h0 r hr0) (hd2 r hr0)
    · exact pr_taylor2 hr.1 (fun u hu => pos 2 u (hsI u hu)) (fun u hu => vel 2 u (hsI u hu))
        (fun u hu => (hA u (hA' u hu)).2.2) (by simpa using x2) (by simpa using x5)
        (hd.h0 r hr0) (hd2 r hr0)
  have hA2 : ∀ r ∈ Ioo 0 h, _ := fun r hr =>
    AT_mem (T := tq2 d h2I B N T) (Qmem_of (hBa r (Ioo_subset_Icc_self hr)))
      (Qmem_of (hBb r (Ioo_subset_Icc_self hr))) hok (hU r hr 0) (hU r hr 1) (hU r hr 2)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact pr_taylor2 hh (pos 0) (vel 0) (fun u hu => (hA u hu).1) (by simpa using x0)
      (by simpa using x3) hd.hh hd.h2
  · exact pr_taylor2 hh (pos 1) (vel 1) (fun u hu => (hA u hu).2.1) (by simpa using x1)
      (by simpa using x4) hd.hh hd.h2
  · exact pr_taylor2 hh (pos 2) (vel 2) (fun u hu => (hA u hu).2.2) (by simpa using x2)
      (by simpa using x5) hd.hh hd.h2
  · exact pr_mvt hh (vel 0) (by simpa using x3) (fun u hu => (hA2 u hu).1) hd.hh
  · exact pr_mvt hh (vel 1) (by simpa using x4) (fun u hu => (hA2 u hu).2.1) hd.hh
  · exact pr_mvt hh (vel 2) (by simpa using x5) (fun u hu => (hA2 u hu).2.2) hd.hh

theorem runS_sound {h : ℝ} (hh : 0 < h) {d : HD} (hd : HDok d h) {h2I : IV}
    (hd2 : ∀ r ∈ Icc 0 h, IV.mem (r ^ 2 / 2) h2I) {chk : St → Bool} (hw : w ≠ 0) :
    ∀ (n : ℕ) {t0 : ℝ} {X Y : St} {N N' : SM}, Icc t0 (t0 + n * h) ⊆ Ioo a b →
      runS d h2I chk n X N = some (Y, N') → St.mem (α t0) X → St.mem (β t0) X →
      SMm (α t0) (β t0) N w → SMm (α (t0 + n * h)) (β (t0 + n * h)) N' w := by
  intro n
  induction n with
  | zero =>
    intro t0 X Y N N' _ hr _ _ hN
    rw [runS.eq_1, Option.some.injEq, Prod.mk.injEq] at hr
    obtain ⟨-, rfl⟩ := hr
    have e : t0 + ((0 : ℕ) : ℝ) * h = t0 := by simp
    rw [e]; exact hN
  | succ k ih =>
    intro t0 X Y N N' hab hr hxa hxb hN
    rw [runS.eq_2, Option.bind_eq_some_iff] at hr
    obtain ⟨⟨B, Y1, N1⟩, hstep, hr⟩ := hr
    · unfold stepS at hstep
      split at hstep
      · simp at hstep
      · rename_i B' Y' hst
        split at hstep
        · simp at hstep
        · rename_i T hT
          simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, rfl, rfl⟩ := hstep
          have hab1 : Icc t0 (t0 + h) ⊆ Ioo a b := fun s hs =>
            hab ⟨hs.1, by push_cast at *; nlinarith [hs.2, (Nat.cast_nonneg k : (0:ℝ) ≤ k)]⟩
          obtain ⟨-, -, hina, hya⟩ := step_sound hα hh hab1 hd hst hxa
          obtain ⟨-, -, hinb, hyb⟩ := step_sound hβ hh hab1 hd hst hxb
          have hok : okSt B' = true := by
            unfold step at hst
            split at hst
            · simp at hst
            · rename_i B2 hB2
              split_ifs at hst
              simp only [Option.some.injEq, Prod.mk.injEq] at hst
              obtain ⟨rfl, -⟩ := hst
              exact (findBox_spec hB2).1
          have hN1 := sec_step hα hβ hh hab1 hd hd2 hina hinb hok hT hw hN
          have hab2 : Icc (t0 + h) (t0 + h + k * h) ⊆ Ioo a b := fun s hs =>
            hab ⟨by linarith [hs.1], by push_cast; linarith [hs.2]⟩
          have := ih hab2 hr hya hyb hN1
          have e : t0 + h + (k : ℝ) * h = t0 + ((k + 1 : ℕ) : ℝ) * h := by push_cast; ring
          rw [e] at this; exact this

end

theorem runS_run {d : HD} {h2I : IV} {chk : St → Bool} :
    ∀ (n : ℕ) {X Y : St} {N N' : SM}, runS d h2I chk n X N = some (Y, N') → run d chk n X = some Y := by
  intro n
  induction n with
  | zero =>
    intro X Y N N' hr
    rw [runS.eq_1, Option.some.injEq, Prod.mk.injEq] at hr
    rw [run.eq_1, hr.1]
  | succ k ih =>
    intro X Y N N' hr
    rw [runS.eq_2, Option.bind_eq_some_iff] at hr
    obtain ⟨⟨B, Y1, N1⟩, hstep, hr⟩ := hr
    · unfold stepS at hstep
      split at hstep
      · simp at hstep
      · rename_i B' Y' hst
        split at hstep
        · simp at hstep
        · simp only [Option.some.injEq, Prod.mk.injEq] at hstep
          obtain ⟨rfl, rfl, rfl⟩ := hstep
          unfold run; rw [hst]; exact ih hr

end Fig8C

-- ===== Near =====

open ComplexConjugate Set Figure8

namespace Fig8C

lemma imc_eq (z w : ℂ) : (conj z * w).im = z.re * w.im - z.im * w.re := by
  simp [Complex.mul_im]; ring

lemma mvt_Icc {f f' : ℝ → ℝ} {x y : ℝ} (hxy : x < y) (hd : ∀ s ∈ Icc x y, HasDerivAt f (f' s) s) :
    ∃ c ∈ Ioo x y, f y - f x = (y - x) * f' c := by
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope f f' hxy
    (fun s hs => (hd s hs).continuousAt.continuousWithinAt)
    (fun s hs => hd s (Ioo_subset_Icc_self hs))
  refine ⟨c, hc, ?_⟩
  rw [he]; field_simp [sub_ne_zero.mpr hxy.ne']

/-- body 0 leaves the origin turning clockwise -/
theorem near_zero {q v a j : ℝ → ℂ} {t1 : ℝ}
    (hq : ∀ s ∈ Icc 0 t1, HasDerivAt q (v s) s) (hv : ∀ s ∈ Icc 0 t1, HasDerivAt v (a s) s)
    (ha : ∀ s ∈ Icc 0 t1, HasDerivAt a (j s) s) (q0 : q 0 = 0) (a0 : a 0 = 0)
    (hre : ∀ s ∈ Icc 0 t1, 0 < (v s).re)
    (hvj : ∀ s ∈ Icc 0 t1, ∀ u ∈ Icc 0 t1, (v s).re * (j u).im - (v s).im * (j u).re < 0) :
    ∀ t ∈ Ioc 0 t1, 0 < (q t).re ∧ (conj (q t) * v t).im < 0 := by
  intro t ht
  have hT : ∀ s ∈ Icc 0 t, s ∈ Icc 0 t1 := fun s hs => ⟨hs.1, hs.2.trans ht.2⟩
  constructor
  · obtain ⟨c, hc, e⟩ := mvt_Icc ht.1 (fun s hs => hasDerivAt_re (hq s (hT s hs)))
    rw [q0, Complex.zero_re] at e
    have := hre c (hT c (Ioo_subset_Icc_self hc))
    nlinarith [ht.1]
  · rw [imc_eq]
    set vt := v t
    -- χ(s) = imc(vt, a s) < 0 for s ∈ (0,t]
    have hχ : ∀ s ∈ Ioc 0 t, vt.re * (a s).im - vt.im * (a s).re < 0 := by
      intro s hs
      have hd : ∀ u ∈ Icc 0 s, HasDerivAt (fun u => vt.re * (a u).im - vt.im * (a u).re)
          (vt.re * (j u).im - vt.im * (j u).re) u := fun u hu =>
        ((hasDerivAt_im (ha u (hT u ⟨hu.1, hu.2.trans hs.2⟩))).const_mul vt.re).sub
          ((hasDerivAt_re (ha u (hT u ⟨hu.1, hu.2.trans hs.2⟩))).const_mul vt.im)
      obtain ⟨c, hc, e⟩ := mvt_Icc hs.1 hd
      rw [a0] at e; simp only [Complex.zero_im, Complex.zero_re, mul_zero, sub_zero] at e
      have := hvj t ⟨ht.1.le, ht.2⟩ c (hT c ⟨hc.1.le, hc.2.le.trans hs.2⟩)
      nlinarith [hs.1]
    -- ψ(s) = imc(v s, vt) < 0 for s ∈ [0,t)
    have hψd : ∀ u ∈ Icc 0 t, HasDerivAt (fun u => (v u).re * vt.im - (v u).im * vt.re)
        ((a u).re * vt.im - (a u).im * vt.re) u := fun u hu =>
      ((hasDerivAt_re (hv u (hT u hu))).mul_const vt.im).sub
        ((hasDerivAt_im (hv u (hT u hu))).mul_const vt.re)
    have hψ : ∀ s ∈ Ico 0 t, (v s).re * vt.im - (v s).im * vt.re < 0 := by
      intro s hs
      obtain ⟨c, hc, e⟩ := mvt_Icc hs.2 (fun u hu => hψd u ⟨hs.1.trans hu.1, hu.2⟩)
      have h1 := hχ c ⟨hs.1.trans_lt hc.1, hc.2.le⟩
      have h2 : (v t).re * vt.im - (v t).im * vt.re = 0 := by simp only [vt]; ring
      have h3 : 0 < t - s := by linarith [hs.2]
      nlinarith
    -- φ(s) = imc(q s, vt): φ(0) = 0, φ' = ψ < 0
    have hφd : ∀ u ∈ Icc 0 t, HasDerivAt (fun u => (q u).re * vt.im - (q u).im * vt.re)
        ((v u).re * vt.im - (v u).im * vt.re) u := fun u hu =>
      ((hasDerivAt_re (hq u (hT u hu))).mul_const vt.im).sub
        ((hasDerivAt_im (hq u (hT u hu))).mul_const vt.re)
    obtain ⟨c, hc, e⟩ := mvt_Icc ht.1 hφd
    rw [q0] at e; simp only [Complex.zero_im, Complex.zero_re, zero_mul, sub_zero] at e
    have := hψ c ⟨hc.1.le, hc.2⟩
    nlinarith [ht.1]

end Fig8C

-- ===== Kraw =====

open Set Metric

namespace Fig8C

/-- Krawczyk / Newton–Kantorovich in sup norm, via Banach's fixed point theorem. -/
theorem kraw_real {F : (Fin 4 → ℝ) → Fin 4 → ℝ} {zc : Fin 4 → ℝ} {r q : ℝ} (hr : 0 ≤ r)
    (hq0 : 0 ≤ q) (hq : q < 1) (C D : Fin 4 → Fin 4 → ℝ)
    (hDC : ∀ i j, ∑ k, D i k * C k j = if i = j then 1 else 0)
    (Rb : Fin 4 → Fin 4 → ℝ) (Mset : Fin 4 → Fin 4 → Set ℝ)
    (hM : ∀ z ∈ closedBall zc r, ∀ z' ∈ closedBall zc r, ∃ m : Fin 4 → Fin 4 → ℝ,
      (∀ k j, m k j ∈ Mset k j) ∧ ∀ k, F z k - F z' k = ∑ j, m k j * (z j - z' j))
    (hR : ∀ m : Fin 4 → Fin 4 → ℝ, (∀ k j, m k j ∈ Mset k j) →
      ∀ i j, |(if i = j then (1 : ℝ) else 0) - ∑ k, C i k * m k j| ≤ Rb i j)
    (hRq : ∀ i, ∑ j, Rb i j ≤ q)
    (cf : Fin 4 → ℝ) (hcf : ∀ i, |∑ k, C i k * F zc k| ≤ cf i)
    (hself : ∀ i, cf i + q * r ≤ r) :
    ∃ z ∈ closedBall zc r, F z = 0 := by
  set Φ : (Fin 4 → ℝ) → Fin 4 → ℝ := fun z i => z i - ∑ k, C i k * F z k
  set B := closedBall zc r
  have key : ∀ z ∈ B, ∀ z' ∈ B, ∀ i, |Φ z i - Φ z' i| ≤ q * dist z z' := by
    intro z hz z' hz' i
    obtain ⟨m, hm, he⟩ := hM z hz z' hz'
    have e : Φ z i - Φ z' i = ∑ j, ((if i = j then (1 : ℝ) else 0) - ∑ k, C i k * m k j) * (z j - z' j) := by
      simp only [Φ]
      have h1 : z i - z' i = ∑ j, (if i = j then (1 : ℝ) else 0) * (z j - z' j) := by
        simp [Finset.sum_ite_eq]
      have h2 : ∑ k, C i k * F z k - ∑ k, C i k * F z' k =
          ∑ j, (∑ k, C i k * m k j) * (z j - z' j) := by
        rw [← Finset.sum_sub_distrib]
        simp_rw [← mul_sub, he, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
      calc z i - ∑ k, C i k * F z k - (z' i - ∑ k, C i k * F z' k)
          = (z i - z' i) - (∑ k, C i k * F z k - ∑ k, C i k * F z' k) := by ring
        _ = _ := by rw [h1, h2, ← Finset.sum_sub_distrib]; simp_rw [sub_mul]
    rw [e]
    have hb : ∀ j, |z j - z' j| ≤ dist z z' := fun j => by
      rw [← Real.dist_eq]; exact dist_le_pi_dist z z' j
    calc |∑ j, ((if i = j then (1 : ℝ) else 0) - ∑ k, C i k * m k j) * (z j - z' j)|
        ≤ ∑ j, |((if i = j then (1 : ℝ) else 0) - ∑ k, C i k * m k j) * (z j - z' j)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j, Rb i j * dist z z' := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [abs_mul]
          exact mul_le_mul (hR m hm i j) (hb j) (abs_nonneg _) ((abs_nonneg _).trans (hR m hm i j))
      _ = (∑ j, Rb i j) * dist z z' := by rw [Finset.sum_mul]
      _ ≤ q * dist z z' := mul_le_mul_of_nonneg_right (hRq i) dist_nonneg
  have hzc : zc ∈ B := mem_closedBall_self hr
  have hmaps : MapsTo Φ B B := by
    intro z hz
    rw [mem_closedBall, dist_pi_le_iff hr]
    intro i
    rw [Real.dist_eq]
    have h1 := key z hz zc hzc i
    have h2 : Φ zc i - zc i = -∑ k, C i k * F zc k := by simp [Φ]
    have hd : dist z zc ≤ r := hz
    calc |Φ z i - zc i| = |(Φ z i - Φ zc i) + (Φ zc i - zc i)| := by ring_nf
      _ ≤ |Φ z i - Φ zc i| + |Φ zc i - zc i| := abs_add_le _ _
      _ ≤ q * r + cf i := by
          rw [h2, abs_neg]
          exact add_le_add (h1.trans (mul_le_mul_of_nonneg_left hd hq0)) (hcf i)
      _ ≤ r := by linarith [hself i]
  have hlip : ∀ x y : B, dist (hmaps.restrict Φ B B x) (hmaps.restrict Φ B B y) ≤ q * dist x y := by
    intro x y
    rw [Subtype.dist_eq, Subtype.dist_eq]
    simp only [MapsTo.val_restrict_apply]
    exact (dist_pi_le_iff (mul_nonneg hq0 dist_nonneg)).mpr fun i => by
      rw [Real.dist_eq]; exact key x x.2 y y.2 i
  have hcon : ContractingWith ⟨q, hq0⟩ (hmaps.restrict Φ B B) :=
    ⟨by exact_mod_cast hq, LipschitzWith.of_dist_le_mul fun x y => hlip x y⟩
  obtain ⟨y, hy, hfix, -⟩ := ContractingWith.exists_fixedPoint' (isClosed_closedBall.isComplete)
    hmaps hcon hzc (edist_ne_top _ _)
  refine ⟨y, hy, ?_⟩
  have hc : ∀ i, ∑ k, C i k * F y k = 0 := by
    intro i
    have := congrFun hfix i
    simp only [Φ] at this
    linarith
  funext k
  have : F y k = ∑ i, D k i * ∑ j, C i j * F y j := by
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [← mul_assoc, ← Finset.sum_mul, hDC]
    simp
  rw [this]; simp [hc]

end Fig8C

-- ===== KData =====

namespace Fig8C

def Cn : Fin 4 → Fin 4 → Int := ![![(-649581455996065220132864), (315042990794022198444032), (724417012536302102380544), (-71443355945845630435328)], ![(-280900204356794128007168), (1208322900831133740564480), (138123856491741710385152), (-119822647877039936241664)], ![(-391965305667181246152704), (97468575714419285164032), (-457214340945818758938624), (-30498024293210599194624)], ![(-442461569238560594198528), (-300563959877703141687296), (182452151214739818545152), (-209118122939930418085888)]]

def qI : Int := 549892801542986806985934

def Dq : Fin 4 → Fin 4 → ℚ := ![![((-71548679977035884284300598094156443123656393114460435577684623360 : ℚ) / 54713850433054746635505947692827649441102807381142169600113026857), ((10482465530802249672064469737983330830732622514110776526449410048 : ℚ) / 18237950144351582211835315897609216480367602460380723200037675619), ((-478637530724495169956258279233832008578173177126916558154570399744 : ℚ) / 273569252165273733177529738464138247205514036905710848000565134285), ((101929646998442246121498556957380545185803062958263026313018212352 : ℚ) / 273569252165273733177529738464138247205514036905710848000565134285)], ![((-7734615437290500174270529252145515561593397086422127495266435072 : ℚ) / 164141551299164239906517843078482948323308422143426508800339080571), ((48707509250225858745500289588813511230837169801442883290974388224 : ℚ) / 54713850433054746635505947692827649441102807381142169600113026857), ((-2212470758577359173012029778791015887558116543362674505482764288 : ℚ) / 820707756495821199532589215392414741616542110717132544001695402855), ((-405098942889327213970941507739220462046758267411801699691419140096 : ℚ) / 820707756495821199532589215392414741616542110717132544001695402855)], ![((143006651126058273960825396094340624697498892701592960436436729856 : ℚ) / 164141551299164239906517843078482948323308422143426508800339080571), ((-7057309179600610453360204723089733862910582534661128911348301824 : ℚ) / 54713850433054746635505947692827649441102807381142169600113026857), ((-1079562675591953381523140061606744807512018274594969377796285005824 : ℚ) / 820707756495821199532589215392414741616542110717132544001695402855), ((-26183596715993203176962952181035737477787989634066135160138498048 : ℚ) / 820707756495821199532589215392414741616542110717132544001695402855)], ![((590045662728776495719896885150858270779182528357243542523376304128 : ℚ) / 164141551299164239906517843078482948323308422143426508800339080571), ((-142702158583113879180553633773583531105687889372033356604498771968 : ℚ) / 54713850433054746635505947692827649441102807381142169600113026857), ((2099447857936359184800153215342176417845257788378616649821760520192 : ℚ) / 820707756495821199532589215392414741616542110717132544001695402855), ((-4832167335850344993038163385939542550429271720367338099487021203456 : ℚ) / 820707756495821199532589215392414741616542110717132544001695402855)]]

end Fig8C

namespace Fig8C

def Row.get (R : Row) : Fin 4 → IV
  | 0 => R.c0
  | 1 => R.c1
  | 2 => R.c2
  | 3 => R.c3

def Mrow : Fin 4 → Row
  | 0 => N10.q0.x.sub N10.q1.x
  | 1 => N10.q0.y.add N10.q1.y
  | 2 => N10.v0.x.add N10.v1.x
  | 3 => N10.v0.y.sub N10.v1.y

def Fpt : Fin 4 → IV
  | 0 => Ppt2.q0.x.sub Ppt2.q1.x
  | 1 => Ppt2.q0.y.add Ppt2.q1.y
  | 2 => Ppt2.v0.x.add Ppt2.v1.x
  | 3 => Ppt2.v0.y.sub Ppt2.v1.y

def sum4 (f : Fin 4 → IV) : IV := ((f 0).add (f 1)).add ((f 2).add (f 3))
def maxabs (a : IV) : Int := max |a.lo| |a.hi|
def Rint (i j : Fin 4) : IV :=
  (ivp (if i = j then S else 0)).sub (sum4 fun k => (ivp (Cn i k)).mul ((Mrow k).get j))
def CFint (i : Fin 4) : IV := sum4 fun k => (ivp (Cn i k)).mul (Fpt k)
def rsum (i : Fin 4) : Int := maxabs (Rint i 0) + maxabs (Rint i 1) + maxabs (Rint i 2) + maxabs (Rint i 3)

def krawOK : Bool :=
  decide (qI < S) && decide (0 ≤ qI) &&
  (List.finRange 4).all (fun i => decide (rsum i ≤ qI) && decide (maxabs (CFint i) * S + qI * RR ≤ RR * S)) &&
  (List.finRange 4).all (fun k => (Mrow k).ne)

theorem krawOK_true : krawOK = true := by decide +kernel

theorem DC_inv : ∀ i j, ∑ k, Dq i k * ((Cn k j : ℚ) / 2 ^ 80) = if i = j then 1 else 0 := by
  decide +kernel

end Fig8C

-- ===== Main1 =====

open ComplexConjugate Set Figure8 Metric

namespace Fig8C

/-! ### parameters, initial states, regularized solutions -/

noncomputable def τ0 : ℝ := 632591398 / 100000000 / 12
noncomputable def hh : ℝ := τ0 / 400

def Zk : Fin 4 → Int := ![Z0, Z1, Z2, Z3]
noncomputable def zc : Fin 4 → ℝ := fun k => toR (Zk k)
noncomputable def rr : ℝ := toR RR

noncomputable def Xs (z : Fin 4 → ℝ) : PS :=
  (![0, ⟨z 0, z 1⟩, -⟨z 0, z 1⟩], ![-2 * ⟨z 2, z 3⟩, ⟨z 2, z 3⟩, ⟨z 2, z 3⟩])

lemma exR (z : Fin 4 → ℝ) : ∃ α : ℝ → PS, α 0 = Xs z ∧
    ∀ t ∈ Ioo (-(3/4) : ℝ) (3/4), HasDerivAt α (FR (1 / 2) (α t)) t :=
  existsR (by norm_num) (Xs z)

noncomputable def αz (z : Fin 4 → ℝ) : ℝ → PS := Classical.choose (exR z)
lemma αz0 (z : Fin 4 → ℝ) : αz z 0 = Xs z := (Classical.choose_spec (exR z)).1
lemma αzD (z : Fin 4 → ℝ) : ∀ t ∈ Ioo (-(3/4) : ℝ) (3/4), HasDerivAt (αz z) (FR (1 / 2) (αz z t)) t :=
  (Classical.choose_spec (exR z)).2

lemma toR_ivp (n : Int) {x : ℝ} (h : x = toR n) : IV.mem x (ivp n) := ⟨h.ge, h.le⟩

lemma ivmem_of {x : ℝ} {lo hi : Int} (h1 : toR lo ≤ x) (h2 : x ≤ toR hi) : IV.mem x ⟨lo, hi⟩ := ⟨h1, h2⟩

lemma Xs_mem (r : Int) (z : Fin 4 → ℝ) (h : ∀ k, |z k - toR (Zk k)| ≤ toR r) :
    St.mem (Xs z) (Xinit r) := by
  have b : ∀ k, toR (Zk k) - toR r ≤ z k ∧ z k ≤ toR (Zk k) + toR r := fun k => by
    have := abs_le.mp (h k); constructor <;> linarith [this.1, this.2]
  have t2 : ∀ n : Int, toR (2 * n) = 2 * toR n := fun n => by unfold toR; push_cast; ring
  obtain ⟨b0, b0'⟩ := b 0; obtain ⟨b1, b1'⟩ := b 1; obtain ⟨b2, b2'⟩ := b 2; obtain ⟨b3, b3'⟩ := b 3
  change toR Z0 - toR r ≤ z 0 at b0; change z 0 ≤ toR Z0 + toR r at b0'
  change toR Z1 - toR r ≤ z 1 at b1; change z 1 ≤ toR Z1 + toR r at b1'
  change toR Z2 - toR r ≤ z 2 at b2; change z 2 ≤ toR Z2 + toR r at b2'
  change toR Z3 - toR r ≤ z 3 at b3; change z 3 ≤ toR Z3 + toR r at b3'
  have e0 : (Xs z).1 0 = 0 := rfl
  have e1 : (Xs z).1 1 = ⟨z 0, z 1⟩ := rfl
  have e2 : (Xs z).1 2 = -⟨z 0, z 1⟩ := rfl
  have e3 : (Xs z).2 0 = -2 * ⟨z 2, z 3⟩ := rfl
  have e4 : (Xs z).2 1 = ⟨z 2, z 3⟩ := rfl
  have e5 : (Xs z).2 2 = ⟨z 2, z 3⟩ := rfl
  have h0 : toR 0 = 0 := by simp [toR]
  unfold St.mem P2.mem Xinit
  rw [e0, e1, e2, e3, e4, e5]
  simp only [ivp, Complex.zero_re, Complex.zero_im, Complex.neg_re, Complex.neg_im, Complex.mul_re,
    Complex.mul_im]
  refine ⟨⟨ivmem_of ?_ ?_, ivmem_of ?_ ?_⟩, ⟨ivmem_of ?_ ?_, ivmem_of ?_ ?_⟩,
    ⟨ivmem_of ?_ ?_, ivmem_of ?_ ?_⟩, ⟨ivmem_of ?_ ?_, ivmem_of ?_ ?_⟩,
    ⟨ivmem_of ?_ ?_, ivmem_of ?_ ?_⟩, ⟨ivmem_of ?_ ?_, ivmem_of ?_ ?_⟩⟩ <;>
    simp only [toR_sub, toR_add, toR_neg, t2, h0] <;> norm_num <;> (try simp only [toR_neg, t2]) <;> linarith

lemma X0_mem {z : Fin 4 → ℝ} (hz : z ∈ closedBall zc rr) : St.mem (Xs z) X0 := by
  apply Xs_mem
  intro k
  have := dist_le_pi_dist z zc k
  rw [Real.dist_eq] at this
  exact this.trans hz

lemma Xpt_mem : St.mem (Xs zc) Xpt := by
  apply Xs_mem; intro k; simp [zc, toR]

end Fig8C

-- ===== Main2 =====

open ComplexConjugate Set Figure8 Metric

namespace Fig8C

lemma hh_pos : 0 < hh := by norm_num [hh, τ0]
lemma τ0_eq : 400 * hh = τ0 := by unfold hh; ring
lemma τ0_lt : τ0 < 3 / 4 := by norm_num [τ0]
lemma τ0_pos : 0 < τ0 := by norm_num [τ0]

lemma hdOK : HDok hd hh := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor <;> norm_num [hd, toR, hh, τ0]
  · constructor <;> norm_num [hd, toR, hh, τ0]
  · constructor <;> norm_num [hd, toR, hh, τ0]
  · intro s hs
    have : hh ≤ toR 1593241821475654355998 := by norm_num [toR, hh, τ0]
    constructor
    · simp only [hd, toR]; norm_num; exact hs.1
    · exact hs.2.trans this

lemma h2OK : ∀ r ∈ Icc 0 hh, IV.mem (r ^ 2 / 2) h2I := by
  intro r hr
  have : hh ^ 2 / 2 ≤ toR 1049865699165990221 := by norm_num [toR, hh, τ0]
  constructor
  · simp only [h2I, toR]; norm_num; positivity
  · refine le_trans ?_ this
    have := pow_le_pow_left₀ hr.1 hr.2 2
    linarith

/-- chunk boundaries -/
def XS : ℕ → St
  | 0 => X0 | 1 => X1 | 2 => X2 | 3 => X3 | 4 => X4 | 5 => X5 | 6 => X6 | 7 => X7 | 8 => X8
  | 9 => X9 | _ => X10
def NS : ℕ → SM
  | 0 => N0 | 1 => N1 | 2 => N2 | 3 => N3 | 4 => N4 | 5 => N5 | 6 => N6 | 7 => N7 | 8 => N8
  | 9 => N9 | _ => N10
def CH (k : ℕ) : St → Bool := if k < 2 then chkNear else chkFar

/-- the kernel-checked certificate -/
structure Cert : Prop where
  chunks : ∀ k < 10, runS hd h2I (CH k) 40 (XS k) (NS k) = some (XS (k + 1), NS (k + 1))
  pt1 : run hd (fun _ => true) 200 Xpt = some Ppt1
  pt2 : run hd (fun _ => true) 200 Ppt1 = some Ppt2

noncomputable def tk (k : ℕ) : ℝ := (40 * k : ℝ) * hh

lemma tk_dom {k : ℕ} (hk : k < 10) : Icc (tk k) (tk k + (40 : ℕ) * hh) ⊆ Ioo (-(3/4) : ℝ) (3/4) := by
  intro s hs
  have h1 : 0 ≤ tk k := by unfold tk; have := hh_pos; positivity
  have hk' : (k : ℝ) ≤ 9 := by exact_mod_cast Nat.lt_succ_iff.mp hk
  have h2 : tk k + (40 : ℕ) * hh ≤ τ0 := by
    unfold tk; rw [← τ0_eq]; push_cast; nlinarith [hh_pos]
  constructor <;> linarith [hs.1, hs.2, τ0_lt]

lemma tk_succ (k : ℕ) : tk k + (40 : ℕ) * hh = tk (k + 1) := by unfold tk; push_cast; ring

theorem box_chain (hc : Cert) {z : Fin 4 → ℝ} (hz : z ∈ closedBall zc rr) :
    ∀ k ≤ 10, St.mem (αz z (tk k)) (XS k) ∧
      ∀ j < k, ∀ s ∈ Icc (tk j) (tk (j + 1)), ∃ B, CH j B = true ∧ okSt B = true ∧ St.mem (αz z s) B := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨?_, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
    have : tk 0 = 0 := by simp [tk]
    rw [this, αz0]; exact X0_mem hz
  | succ k ih =>
    intro hk
    obtain ⟨hx, hprev⟩ := ih (Nat.le_of_succ_le hk)
    have hk' : k < 10 := hk
    obtain ⟨hy, hall⟩ := run_sound (αzD z) hh_pos hdOK 40 (tk_dom hk') (runS_run 40 (hc.chunks k hk')) hx
    rw [tk_succ] at hy hall
    refine ⟨hy, fun j hj s hs => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj | hj
    · exact hprev j hj s hs
    · subst hj; exact hall (by norm_num) s hs

theorem sec_chain (hc : Cert) {z z' : Fin 4 → ℝ} (hz : z ∈ closedBall zc rr)
    (hz' : z' ∈ closedBall zc rr) (hw : z - z' ≠ 0) (h0 : SMm (Xs z) (Xs z') N0 (z - z')) :
    ∀ k ≤ 10, SMm (αz z (tk k)) (αz z' (tk k)) (NS k) (z - z') := by
  intro k
  induction k with
  | zero =>
    intro _
    have : tk 0 = 0 := by simp [tk]
    rw [this, αz0, αz0]; exact h0
  | succ k ih =>
    intro hk
    have hk' : k < 10 := hk
    have hN := ih (Nat.le_of_succ_le hk)
    have hx := (box_chain hc hz k (Nat.le_of_succ_le hk)).1
    have hx' := (box_chain hc hz' k (Nat.le_of_succ_le hk)).1
    have := runS_sound (αzD z) (αzD z') hh_pos hdOK h2OK hw 40 (tk_dom hk') (hc.chunks k hk') hx hx' hN
    rwa [tk_succ] at this

end Fig8C

-- ===== Main3 =====

open ComplexConjugate Set Figure8 Metric

namespace Fig8C

lemma toR_S : toR S = 1 := by norm_num [toR, S]
lemma toR_zero : toR 0 = 0 := by simp [toR]

lemma row_e0 {w : Fin 4 → ℝ} {x : ℝ} (c : Int) (h : x = toR c * w 0) : Row.mem x (erow 0 c) w :=
  ⟨toR c, 0, 0, 0, toR_ivp _ rfl, toR_ivp _ toR_zero.symm, toR_ivp _ toR_zero.symm,
    toR_ivp _ toR_zero.symm, by rw [h]; ring⟩
lemma row_e1 {w : Fin 4 → ℝ} {x : ℝ} (c : Int) (h : x = toR c * w 1) : Row.mem x (erow 1 c) w :=
  ⟨0, toR c, 0, 0, toR_ivp _ toR_zero.symm, toR_ivp _ rfl, toR_ivp _ toR_zero.symm,
    toR_ivp _ toR_zero.symm, by rw [h]; ring⟩
lemma row_e2 {w : Fin 4 → ℝ} {x : ℝ} (c : Int) (h : x = toR c * w 2) : Row.mem x (erow 2 c) w :=
  ⟨0, 0, toR c, 0, toR_ivp _ toR_zero.symm, toR_ivp _ toR_zero.symm, toR_ivp _ rfl,
    toR_ivp _ toR_zero.symm, by rw [h]; ring⟩
lemma row_e3 {w : Fin 4 → ℝ} {x : ℝ} (c : Int) (h : x = toR c * w 3) : Row.mem x (erow 3 c) w :=
  ⟨0, 0, 0, toR c, toR_ivp _ toR_zero.symm, toR_ivp _ toR_zero.symm, toR_ivp _ toR_zero.symm,
    toR_ivp _ rfl, by rw [h]; ring⟩
lemma row_z {w : Fin 4 → ℝ} {x : ℝ} (h : x = 0) : Row.mem x zrow w :=
  ⟨0, 0, 0, 0, toR_ivp _ toR_zero.symm, toR_ivp _ toR_zero.symm, toR_ivp _ toR_zero.symm,
    toR_ivp _ toR_zero.symm, by rw [h]; ring⟩

lemma N0_mem (z z' : Fin 4 → ℝ) : SMm (Xs z) (Xs z') N0 (z - z') := by
  have tS : toR S = 1 := toR_S
  have tnS : toR (-S) = -1 := by rw [toR_neg, tS]
  have t2S : toR (-2 * S) = -2 := by unfold toR S; norm_num
  refine ⟨⟨row_z ?_, row_z ?_⟩, ⟨row_e0 _ ?_, row_e1 _ ?_⟩, ⟨row_e0 _ ?_, row_e1 _ ?_⟩,
    ⟨row_e2 _ ?_, row_e3 _ ?_⟩, ⟨row_e2 _ ?_, row_e3 _ ?_⟩, ⟨row_e2 _ ?_, row_e3 _ ?_⟩⟩ <;>
    simp only [Xs, tS, tnS, t2S, Pi.sub_apply] <;> simp <;> ring

/-! ### conservation of the center of mass -/

lemma phiR_neg (ρ : ℝ) (d : ℂ) : phiR ρ (-d) = -phiR ρ d := by
  unfold phiR; rw [norm_neg, neg_div]

lemma accelR_sum (ρ : ℝ) (q : Fin 3 → ℂ) : ∑ i, accelR ρ q i = 0 := by
  unfold accelR
  simp only [Fin.sum_univ_three]
  have h1 : q 0 - q 1 = -(q 1 - q 0) := by ring
  have h2 : q 0 - q 2 = -(q 2 - q 0) := by ring
  have h3 : q 1 - q 2 = -(q 2 - q 1) := by ring
  rw [h1, h2, h3, phiR_neg, phiR_neg, phiR_neg]
  simp [phiR]; ring

lemma const_of_deriv_zero {f : ℝ → ℂ} {t : ℝ} (ht : 0 < t)
    (hd : ∀ s ∈ Icc 0 t, HasDerivAt f 0 s) : f t = f 0 := by
  obtain ⟨c1, -, e1⟩ := mvt_Icc ht (fun s hs => hasDerivAt_re (hd s hs))
  obtain ⟨c2, -, e2⟩ := mvt_Icc ht (fun s hs => hasDerivAt_im (hd s hs))
  simp at e1 e2
  apply Complex.ext <;> linarith

theorem com_zero (z : Fin 4 → ℝ) {t : ℝ} (ht : t ∈ Ioo 0 (3/4 : ℝ)) :
    ∑ i, (αz z t).1 i = 0 ∧ ∑ i, (αz z t).2 i = 0 := by
  have hdom : ∀ s ∈ Icc 0 t, s ∈ Ioo (-(3/4) : ℝ) (3/4) := fun s hs =>
    ⟨by linarith [hs.1], by linarith [hs.2, ht.2]⟩
  have hv : ∀ s ∈ Icc 0 t, HasDerivAt (fun s => ∑ i, (αz z s).2 i) 0 s := fun s hs => by
    have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => dvel (αzD z) (hdom s hs) i
    rwa [accelR_sum] at this
  have hP : ∀ s ∈ Icc 0 t, ∑ i, (αz z s).2 i = 0 := fun s hs => by
    rcases hs.1.lt_or_eq with h | h
    · rw [const_of_deriv_zero h (fun r hr => hv r ⟨hr.1, hr.2.trans hs.2⟩), αz0]
      simp [Xs, Fin.sum_univ_three]; ring
    · subst h; rw [αz0]; simp [Xs, Fin.sum_univ_three]; ring
  have hq : ∀ s ∈ Icc 0 t, HasDerivAt (fun s => ∑ i, (αz z s).1 i) 0 s := fun s hs => by
    have := HasDerivAt.fun_sum (u := Finset.univ) fun i _ => dpos (αzD z) (hdom s hs) i
    rwa [hP s hs] at this
  refine ⟨?_, hP t ⟨ht.1.le, le_rfl⟩⟩
  rw [const_of_deriv_zero ht.1 hq, αz0]
  simp [Xs, Fin.sum_univ_three]

end Fig8C

-- ===== Main4 =====

open ComplexConjugate Set Figure8 Metric

namespace Fig8C

/-- the shooting map -/
noncomputable def Gs (x : PS) : Fin 4 → ℝ :=
  ![(x.1 0 - x.1 1).re, (x.1 0 + x.1 1).im, (x.2 0 + x.2 1).re, (x.2 0 - x.2 1).im]
noncomputable def Fz (z : Fin 4 → ℝ) : Fin 4 → ℝ := Gs (αz z τ0)

lemma tk10 : tk 10 = τ0 := by unfold tk; rw [← τ0_eq]; push_cast; ring

lemma Row.mem_iff_sum {x : ℝ} {R : Row} {w : Fin 4 → ℝ} (h : Row.mem x R w) :
    ∃ m : Fin 4 → ℝ, (∀ j, IV.mem (m j) (R.get j)) ∧ x = ∑ j, m j * w j := by
  obtain ⟨m0, m1, m2, m3, h0, h1, h2, h3, rfl⟩ := h
  refine ⟨![m0, m1, m2, m3], fun j => ?_, by simp [Fin.sum_univ_four]⟩
  fin_cases j <;> assumption

lemma Fz_diff (hc : Cert) {z z' : Fin 4 → ℝ} (hz : z ∈ closedBall zc rr)
    (hz' : z' ∈ closedBall zc rr) (hw : z - z' ≠ 0) :
    ∀ k, Row.mem (Fz z k - Fz z' k) (Mrow k) (z - z') := by
  have h := sec_chain hc hz hz' hw (N0_mem z z') 10 le_rfl
  rw [tk10] at h
  obtain ⟨m0, m1, -, m3, m4, -⟩ := h
  intro k
  fin_cases k
  · have := Row.sub_mem m0.1 m1.1
    convert this using 1
    · simp [Fz, Gs]; ring
    · rfl
  · have := Row.add_mem m0.2 m1.2
    convert this using 1
    · simp [Fz, Gs]; ring
    · rfl
  · have := Row.add_mem m3.1 m4.1
    convert this using 1
    · simp [Fz, Gs]; ring
    · rfl
  · have := Row.sub_mem m3.2 m4.2
    convert this using 1
    · simp [Fz, Gs]; ring
    · rfl

lemma Fz_pt (hc : Cert) : ∀ k, IV.mem (Fz zc k) (Fpt k) := by
  have hdom1 : Icc 0 (0 + (200 : ℕ) * hh) ⊆ Ioo (-(3/4) : ℝ) (3/4) := fun s hs => by
    have : (200 : ℕ) * hh ≤ τ0 := by rw [← τ0_eq]; push_cast; nlinarith [hh_pos]
    constructor <;> linarith [hs.1, hs.2, τ0_lt]
  have h1 := (run_sound (αzD zc) hh_pos hdOK 200 hdom1 hc.pt1 (by rw [αz0]; exact Xpt_mem)).1
  have hdom2 : Icc (0 + (200 : ℕ) * hh) (0 + (200 : ℕ) * hh + (200 : ℕ) * hh) ⊆
      Ioo (-(3/4) : ℝ) (3/4) := fun s hs => by
    have : (200 : ℕ) * hh + (200 : ℕ) * hh = τ0 := by rw [← τ0_eq]; push_cast; ring
    constructor <;> nlinarith [hs.1, hs.2, τ0_lt, hh_pos]
  have h2 := (run_sound (αzD zc) hh_pos hdOK 200 hdom2 hc.pt2 h1).1
  have e : 0 + ((200 : ℕ) : ℝ) * hh + ((200 : ℕ) : ℝ) * hh = τ0 := by rw [← τ0_eq]; push_cast; ring
  rw [e] at h2
  obtain ⟨m0, m1, -, m3, m4, -⟩ := h2
  intro k
  fin_cases k
  · have := IV.sub_mem m0.1 m1.1; convert this using 1
    · simp [Fz, Gs]
    · rfl
  · have := IV.add_mem m0.2 m1.2; convert this using 1
    · simp [Fz, Gs]
    · rfl
  · have := IV.add_mem m3.1 m4.1; convert this using 1
    · simp [Fz, Gs]
    · rfl
  · have := IV.sub_mem m3.2 m4.2; convert this using 1
    · simp [Fz, Gs]
    · rfl

end Fig8C

-- ===== Main5 =====

open ComplexConjugate Set Figure8 Metric

namespace Fig8C

lemma sum4_mem {f : Fin 4 → ℝ} {F : Fin 4 → IV} (h : ∀ k, IV.mem (f k) (F k)) :
    IV.mem (∑ k, f k) (sum4 F) := by
  rw [Fin.sum_univ_four]
  have := IV.add_mem (IV.add_mem (h 0) (h 1)) (IV.add_mem (h 2) (h 3))
  convert this using 1
  · ring
  · rfl

lemma toR_abs (n : Int) : toR |n| = |toR n| := by
  unfold toR; rw [abs_div]; push_cast; rw [abs_of_pos (by positivity : (0:ℝ) < 2 ^ 80)]

lemma abs_le_maxabs {x : ℝ} {a : IV} (h : IV.mem x a) : |x| ≤ toR (maxabs a) := by
  have hm : toR (maxabs a) = max |toR a.lo| |toR a.hi| := by
    unfold maxabs
    rcases le_total |a.lo| |a.hi| with h' | h'
    · rw [max_eq_right h', max_eq_right, toR_abs]; rw [← toR_abs, ← toR_abs]; exact toR_le h'
    · rw [max_eq_left h', max_eq_left, toR_abs]; rw [← toR_abs, ← toR_abs]; exact toR_le h'
  rw [hm]
  obtain ⟨h1, h2⟩ := h
  exact abs_le_max_abs_abs h1 h2

lemma Row.get_ne {R : Row} (h : R.ne = true) (j : Fin 4) : toR (R.get j).lo ≤ toR (R.get j).hi := by
  unfold Row.ne at h; simp only [Bool.and_eq_true] at h
  obtain ⟨⟨⟨i0, i1⟩, i2⟩, i3⟩ := h
  fin_cases j
  · exact IV.ne_spec i0
  · exact IV.ne_spec i1
  · exact IV.ne_spec i2
  · exact IV.ne_spec i3

lemma krawOK_spec : qI < S ∧ 0 ≤ qI ∧
    (∀ i, rsum i ≤ qI ∧ maxabs (CFint i) * S + qI * RR ≤ RR * S) ∧ ∀ k, (Mrow k).ne = true := by
  have h := krawOK_true
  simp only [krawOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_finRange,
    forall_const] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2, h.2⟩

theorem exists_zero (hc : Cert) : ∃ z ∈ closedBall zc rr, Fz z = 0 := by
  obtain ⟨hqS, hq0, hrows, hne⟩ := krawOK_spec
  have hS : toR S = 1 := toR_S
  have hrr : 0 ≤ rr := toR_nonneg (by norm_num [RR])
  refine kraw_real (F := Fz) (zc := zc) (r := rr) (q := toR qI) hrr (toR_nonneg hq0)
    (by rw [← hS]; exact toR_lt hqS)
    (fun i k => toR (Cn i k)) (fun i k => (Dq i k : ℝ)) ?_
    (fun i j => toR (maxabs (Rint i j))) (fun k j => {x | IV.mem x ((Mrow k).get j)}) ?_ ?_ ?_
    (fun i => toR (maxabs (CFint i))) ?_ ?_
  · intro i j
    have := congrArg (fun x : ℚ => (x : ℝ)) (DC_inv i j)
    simp only [Rat.cast_sum, Rat.cast_mul, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow,
      Rat.cast_ofNat] at this
    rw [show (∑ k, (Dq i k : ℝ) * toR (Cn k j)) = ∑ k, (Dq i k : ℝ) * ((Cn k j : ℝ) / 2 ^ 80) from rfl,
      this]
    split_ifs <;> simp
  · intro z hz z' hz'
    by_cases hw : z - z' = 0
    · have he : z = z' := sub_eq_zero.mp hw
      subst he
      refine ⟨fun k j => toR ((Mrow k).get j).lo, fun k j => ⟨le_rfl, Row.get_ne (hne k) j⟩,
        fun k => by simp⟩
    · have hd := Fz_diff hc hz hz' hw
      choose m hm he using fun k => Row.mem_iff_sum (hd k)
      exact ⟨m, fun k j => hm k j, fun k => by rw [he k]; rfl⟩
  · intro m hm i j
    apply abs_le_maxabs
    unfold Rint
    apply IV.sub_mem
    · split_ifs <;> [exact toR_ivp _ hS.symm; exact toR_ivp _ toR_zero.symm]
    · exact sum4_mem fun k => IV.mul_mem (toR_ivp _ rfl) (hm k j)
  · intro i
    have := (hrows i).1
    unfold rsum at this
    rw [Fin.sum_univ_four]
    have := toR_le this
    simp only [toR_add] at this
    exact this
  · intro i
    apply abs_le_maxabs
    exact sum4_mem fun k => IV.mul_mem (toR_ivp _ rfl) (Fz_pt hc k)
  · intro i
    have h := (hrows i).2
    have h' : ((maxabs (CFint i) * S + qI * RR : Int) : ℝ) ≤ ((RR * S : Int) : ℝ) := by exact_mod_cast h
    simp only [rr, toR, S] at h' ⊢
    push_cast at h' ⊢
    have h80 : (2:ℝ)^80 = 1208925819614629174706176 := by norm_num
    rw [h80, div_mul_div_comm, div_add_div _ _ (by norm_num) (by norm_num),
      div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith [h']

end Fig8C

-- ===== Core2 =====

open ComplexConjugate Set Filter Topology

namespace Figure8

lemma accel_perm (σ : Equiv.Perm (Fin 3)) (q : Fin 3 → ℂ) (i : Fin 3) :
    accel (fun k => q (σ k)) i = accel q (σ i) := by
  rw [accel_eq_sum, accel_eq_sum]
  exact Equiv.sum_comp σ (fun j => (q j - q (σ i)) / ((‖q j - q (σ i)‖ ^ 3 : ℝ) : ℂ))

lemma accel_neg (q : Fin 3 → ℂ) (i : Fin 3) : accel (fun k => -q k) i = -accel q i := by
  rw [accel_eq_sum, accel_eq_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [show -q j - -q i = -(q j - q i) by ring, norm_neg, neg_div]

lemma accel_conj (q : Fin 3 → ℂ) (i : Fin 3) :
    accel (fun k => conj (q k)) i = conj (accel q i) := by
  rw [accel_eq_sum, accel_eq_sum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← map_sub, Complex.norm_conj, map_div₀, Complex.conj_ofReal]

/-! ### transforms of solutions -/

lemma isSolAt_perm (σ : Equiv.Perm (Fin 3)) {y : ℝ → Fin 3 → ℂ} {t : ℝ} (h : IsSolAt y t) :
    IsSolAt (fun s k => y s (σ k)) t := by
  refine ⟨fun i j hij => h.1 _ _ (σ.injective.ne hij), fun i => h.2.1 (σ i), fun i => ?_⟩
  rw [h.2.2 (σ i), accel_perm]

lemma isSolAt_neg {y : ℝ → Fin 3 → ℂ} {t : ℝ} (h : IsSolAt y t) :
    IsSolAt (fun s k => -y s k) t := by
  refine ⟨fun i j hij e => h.1 i j hij (neg_inj.mp e), fun i => (h.2.1 i).neg, fun i => ?_⟩
  have e1 : (fun s => -y s i) = -(fun s => y s i) := rfl
  rw [e1, deriv.neg', show (fun x => -deriv (fun s => y s i) x) = -(deriv fun s => y s i) from rfl,
    deriv.neg, h.2.2 i, accel_neg]

lemma isSolAt_conj {y : ℝ → Fin 3 → ℂ} {t : ℝ} (h : IsSolAt y t) :
    IsSolAt (fun s k => conj (y s k)) t := by
  refine ⟨fun i j hij e => h.1 i j hij ((starRingEnd ℂ).injective e), fun i => ?_, fun i => ?_⟩
  · have hc : ContDiff ℝ 2 (fun z : ℂ => conj z) := Complex.conjCLE.contDiff
    exact hc.contDiffAt.comp t (h.2.1 i)
  · have e1 := deriv.star' (𝕜 := ℝ) (f := fun s => y s i)
    have e2 := deriv.star' (𝕜 := ℝ) (f := deriv fun s => y s i)
    simp only [Complex.star_def] at e1 e2
    rw [e1, e2]
    show conj (deriv (deriv fun s => y s i) t) = _
    rw [h.2.2 i, accel_conj]

lemma isSolAt_shift (c : ℝ) {y : ℝ → Fin 3 → ℂ} {t : ℝ} (h : IsSolAt y (t + c)) :
    IsSolAt (fun s => y (s + c)) t := by
  refine ⟨h.1, fun i => ?_, fun i => ?_⟩
  · exact (h.2.1 i).comp t ((contDiffAt_id).add contDiffAt_const)
  · have e1 : deriv (fun s => y (s + c) i) = fun s => deriv (fun s => y s i) (s + c) := by
      funext s; exact deriv_comp_add_const (f := fun s => y s i) ..
    rw [e1, deriv_comp_add_const (f := deriv fun s => y s i), h.2.2 i]

lemma isSolAt_reflect (c : ℝ) {y : ℝ → Fin 3 → ℂ} {t : ℝ} (h : IsSolAt y (c - t)) :
    IsSolAt (fun s => y (c - s)) t := by
  refine ⟨h.1, fun i => ?_, fun i => ?_⟩
  · exact (h.2.1 i).comp t (contDiffAt_const.sub contDiffAt_id)
  · have e1 : deriv (fun s => y (c - s) i) = fun s => -deriv (fun s => y s i) (c - s) := by
      funext s; exact deriv_comp_const_sub (f := fun s => y s i) ..
    rw [e1, show (fun s => -deriv (fun s => y s i) (c - s))
        = -(fun s => deriv (fun s => y s i) (c - s)) from rfl, deriv.neg,
      deriv_comp_const_sub (f := deriv fun s => y s i), neg_neg, h.2.2 i]

/-! ### lifts of transforms -/

lemma lift_perm (σ : Equiv.Perm (Fin 3)) (y : ℝ → Fin 3 → ℂ) (t : ℝ) :
    lift (fun s k => y s (σ k)) t = (fun k => (lift y t).1 (σ k), fun k => (lift y t).2 (σ k)) :=
  rfl

lemma lift_neg (y : ℝ → Fin 3 → ℂ) (t : ℝ) :
    lift (fun s k => -y s k) t = (fun k => -(lift y t).1 k, fun k => -(lift y t).2 k) := by
  simp only [lift, Prod.mk.injEq, true_and]
  funext k
  exact deriv.neg

lemma lift_conj (y : ℝ → Fin 3 → ℂ) (t : ℝ) :
    lift (fun s k => conj (y s k)) t = (fun k => conj ((lift y t).1 k), fun k => conj ((lift y t).2 k)) := by
  simp only [lift, Prod.mk.injEq, true_and]
  funext k
  exact deriv.star (𝕜 := ℝ) (f := fun s => y s k)

lemma lift_shift (c : ℝ) (y : ℝ → Fin 3 → ℂ) (t : ℝ) :
    lift (fun s => y (s + c)) t = lift y (t + c) := by
  simp only [lift, Prod.mk.injEq, true_and]
  funext k
  exact deriv_comp_add_const (f := fun s => y s k) ..

lemma lift_reflect (c : ℝ) (y : ℝ → Fin 3 → ℂ) (t : ℝ) :
    lift (fun s => y (c - s)) t = ((lift y (c - t)).1, fun k => -(lift y (c - t)).2 k) := by
  simp only [lift, Prod.mk.injEq, true_and]
  funext k
  exact deriv_comp_const_sub (f := fun s => y s k) ..

end Figure8

-- ===== Core3 =====

open ComplexConjugate Set Filter Topology

namespace Figure8

lemma isSolAt_congr {y z : ℝ → Fin 3 → ℂ} {t : ℝ} (h : y =ᶠ[𝓝 t] z) (hy : IsSolAt y t) :
    IsSolAt z t := by
  have hc : ∀ i, (fun s => y s i) =ᶠ[𝓝 t] (fun s => z s i) := fun i => h.mono fun s hs => congrFun hs i
  have ht : y t = z t := h.eq_of_nhds
  refine ⟨fun i j hij => by rw [← ht]; exact hy.1 i j hij,
    fun i => (hy.2.1 i).congr_of_eventuallyEq (hc i).symm, fun i => ?_⟩
  have hd : (deriv fun s => y s i) =ᶠ[𝓝 t] (deriv fun s => z s i) := (hc i).deriv
  rw [← hd.deriv_eq, ← ht, hy.2.2 i]

lemma lift_congr {y z : ℝ → Fin 3 → ℂ} {t : ℝ} (h : y =ᶠ[𝓝 t] z) : lift y t = lift z t := by
  have hc : ∀ i, (fun s => y s i) =ᶠ[𝓝 t] (fun s => z s i) := fun i => h.mono fun s hs => congrFun hs i
  simp only [lift, h.eq_of_nhds, Prod.mk.injEq, true_and]
  funext i; exact (hc i).deriv_eq

/-- an equality of solutions on an open set gives eventual equality -/
lemma eventuallyEq_of_lift {y z : ℝ → Fin 3 → ℂ} {a b t : ℝ} (ht : t ∈ Ioo a b)
    (h : ∀ s ∈ Ioo a b, lift y s = lift z s) : y =ᶠ[𝓝 t] z := by
  filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs
  exact congrArg Prod.fst (h s hs)

/-! ### the symmetry operations -/

/-- `k ↦ k + 1` -/
def rot : Equiv.Perm (Fin 3) := finRotate 3
/-- `k ↦ 1 - k` -/
def sw01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1
/-- `k ↦ -k` -/
def sw12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2

lemma rot_pow_three : rot ^ (3 : ℤ) = 1 := by
  ext k; fin_cases k <;> rfl

/-- `z ↦ (-conj)^n z` -/
noncomputable def sg (n : ℤ) (z : ℂ) : ℂ := if Even n then z else -conj z

lemma sg_succ (n : ℤ) (z : ℂ) : sg (n + 1) z = -conj (sg n z) := by
  unfold sg
  by_cases h : Even n
  · have : ¬ Even (n + 1) := by rw [Int.even_add_one]; exact not_not.mpr h
    simp [h, this]
  · have : Even (n + 1) := by rw [Int.even_add_one]; exact h
    simp [h, this]

/-- the `n`-th power of the shift `q_k(t + 2τ) = -conj q_{k-1}(t)` -/
noncomputable def Shn (τ : ℝ) (n : ℤ) (W : ℝ → Fin 3 → ℂ) : ℝ → Fin 3 → ℂ :=
  fun t k => sg n (W (t - 2 * τ * n) ((rot ^ (-n)) k))

lemma isSolAt_sg (n : ℤ) {y : ℝ → Fin 3 → ℂ} {t : ℝ} (h : IsSolAt y t) :
    IsSolAt (fun s k => sg n (y s k)) t := by
  unfold sg
  by_cases hn : Even n
  · simpa [hn] using h
  · simpa [hn] using isSolAt_neg (isSolAt_conj h)

lemma isSolAt_Shn (τ : ℝ) (n : ℤ) {W : ℝ → Fin 3 → ℂ} {t : ℝ} (h : IsSolAt W (t - 2 * τ * n)) :
    IsSolAt (Shn τ n W) t := by
  have h1 : IsSolAt (fun s => W (s + -(2 * τ * n))) t := isSolAt_shift _ (by simpa [sub_eq_add_neg] using h)
  have h2 := isSolAt_sg n (isSolAt_perm (rot ^ (-n)) h1)
  have e : Shn τ n W = fun s k => sg n (W (s + -(2 * τ * n)) ((rot ^ (-n)) k)) := by
    funext s k; simp only [Shn, sub_eq_add_neg]
  rw [e]; exact h2

lemma lift_sg (n : ℤ) (y : ℝ → Fin 3 → ℂ) (t : ℝ) :
    lift (fun s k => sg n (y s k)) t = (fun k => sg n ((lift y t).1 k), fun k => sg n ((lift y t).2 k)) := by
  unfold sg
  by_cases hn : Even n
  · simp [hn]
  · simp only [hn, if_false]
    rw [lift_neg (fun s k => conj (y s k)), lift_conj]

lemma lift_Shn (τ : ℝ) (n : ℤ) (W : ℝ → Fin 3 → ℂ) (t : ℝ) :
    lift (Shn τ n W) t = (fun k => sg n ((lift W (t - 2 * τ * n)).1 ((rot ^ (-n)) k)),
      fun k => sg n ((lift W (t - 2 * τ * n)).2 ((rot ^ (-n)) k))) := by
  have e : Shn τ n W = fun s k => sg n ((fun s k => (fun s => W (s + -(2 * τ * n))) s ((rot ^ (-n)) k)) s k) := by
    funext s k; simp [Shn, sub_eq_add_neg]
  rw [e, lift_sg, lift_perm, lift_shift]
  simp [sub_eq_add_neg]

lemma sg_negconj (n : ℤ) (z : ℂ) : sg n (-conj z) = -conj (sg n z) := by
  unfold sg; split_ifs <;> simp

lemma Shn_one_Shn (τ : ℝ) (m : ℤ) (W : ℝ → Fin 3 → ℂ) :
    Shn τ m (Shn τ 1 W) = Shn τ (m + 1) W := by
  funext t k
  simp only [Shn]
  rw [sg_succ]
  have hr : (rot ^ (-1 : ℤ)) ((rot ^ (-m)) k) = (rot ^ (-(m + 1))) k := by
    rw [← Equiv.Perm.mul_apply, ← zpow_add]; congr 2; ring
  have ht : t - 2 * τ * m - 2 * τ * ((1 : ℤ) : ℝ) = t - 2 * τ * ((m + 1 : ℤ) : ℝ) := by
    push_cast; ring
  have h1 : ∀ z : ℂ, sg 1 z = -conj z := fun z => by simp [sg]
  rw [h1, hr, ht, sg_negconj]

end Figure8

-- ===== Core4 =====

open ComplexConjugate Set Filter Topology

namespace Figure8

/-- the data of the fundamental arc `[0, τ] = [0, T/12]` -/
structure ArcData (τ ε : ℝ) (y : ℝ → Fin 3 → ℂ) : Prop where
  tau_pos : 0 < τ
  eps_pos : 0 < ε
  sol : ∀ t ∈ Ioo (-ε) (τ + ε), IsSolAt y t
  i0 : y 0 0 = 0
  i1 : y 0 2 = -y 0 1
  i2 : deriv (fun s => y s 1) 0 = deriv (fun s => y s 2) 0
  f0 : y τ 0 = conj (y τ 1)
  f1 : y τ 2 = conj (y τ 2)
  f2 : deriv (fun s => y s 0) τ = -conj (deriv (fun s => y s 1) τ)
  f3 : deriv (fun s => y s 2) τ = -conj (deriv (fun s => y s 2) τ)

/-- reflection about `τ`: `q_k(2τ - t) = conj q_{1-k}(t)` -/
noncomputable def Rp (τ : ℝ) (y : ℝ → Fin 3 → ℂ) : ℝ → Fin 3 → ℂ :=
  fun t k => conj (y (2 * τ - t) (sw01 k))

noncomputable def Zf (τ : ℝ) (y : ℝ → Fin 3 → ℂ) : ℝ → Fin 3 → ℂ :=
  fun t => if t ≤ τ then y t else Rp τ y t

noncomputable def Qf (τ : ℝ) (y : ℝ → Fin 3 → ℂ) : ℝ → Fin 3 → ℂ :=
  fun t => Shn τ ⌊t / (2 * τ)⌋ (Zf τ y) t

variable {τ ε : ℝ} {y : ℝ → Fin 3 → ℂ}

@[simp] lemma sw01_0 : sw01 0 = 1 := rfl
@[simp] lemma sw01_1 : sw01 1 = 0 := rfl
@[simp] lemma sw01_2 : sw01 2 = 2 := rfl
@[simp] lemma sw12_0 : sw12 0 = 0 := rfl
@[simp] lemma sw12_1 : sw12 1 = 2 := rfl
@[simp] lemma sw12_2 : sw12 2 = 1 := rfl
@[simp] lemma rot_0 : rot 0 = 1 := rfl
@[simp] lemma rot_1 : rot 1 = 2 := rfl
@[simp] lemma rot_2 : rot 2 = 0 := rfl
@[simp] lemma rots_0 : rot.symm 0 = 2 := rfl
@[simp] lemma rots_1 : rot.symm 1 = 0 := rfl
@[simp] lemma rots_2 : rot.symm 2 = 1 := rfl

lemma Rp_eq (τ : ℝ) (y : ℝ → Fin 3 → ℂ) :
    Rp τ y = fun s k => conj ((fun s k => (fun s => y (2 * τ - s)) s (sw01 k)) s k) := rfl

lemma Rp_sol (h : ArcData τ ε y) : ∀ t ∈ Ioo (τ - ε) (2 * τ + ε), IsSolAt (Rp τ y) t := by
  intro t ht
  rw [Rp_eq]
  exact isSolAt_conj (isSolAt_perm sw01 (isSolAt_reflect _ (h.sol _ ⟨by linarith [ht.2], by linarith [ht.1]⟩)))

lemma lift_Rp (τ : ℝ) (y : ℝ → Fin 3 → ℂ) (t : ℝ) :
    lift (Rp τ y) t = (fun k => conj ((lift y (2 * τ - t)).1 (sw01 k)),
      fun k => -conj ((lift y (2 * τ - t)).2 (sw01 k))) := by
  rw [Rp_eq, lift_conj, lift_perm, lift_reflect]
  simp

lemma lift_Rp_tau (h : ArcData τ ε y) : lift (Rp τ y) τ = lift y τ := by
  rw [lift_Rp, show 2 * τ - τ = τ by ring]
  simp only [lift, Prod.mk.injEq]
  constructor
  · funext k; fin_cases k
    · simp [h.f0]
    · simp [h.f0]
    · simp; rw [← h.f1]
  · funext k; fin_cases k
    · simp [h.f2]
    · simp [h.f2]
    · simp; exact h.f3.symm

lemma y_eq_Rp (h : ArcData τ ε y) : ∀ t ∈ Ioo (τ - ε) (τ + ε), lift y t = lift (Rp τ y) t := by
  have := h.tau_pos; have := h.eps_pos
  refine sol_unique (fun t ht => h.sol t ⟨by linarith [ht.1], ht.2⟩)
    (fun t ht => Rp_sol h t ⟨ht.1, by linarith [ht.2]⟩) ⟨by linarith, by linarith⟩ (lift_Rp_tau h).symm

lemma Zf_eq_y (h : ArcData τ ε y) : ∀ t ∈ Ioo (-ε) (τ + ε), Zf τ y t = y t := by
  intro t ht
  unfold Zf
  split_ifs with hle
  · rfl
  · have := h.eps_pos
    exact (congrArg Prod.fst (y_eq_Rp h t ⟨by linarith, ht.2⟩)).symm

lemma Zf_eq_Rp (h : ArcData τ ε y) : ∀ t ∈ Ioi (τ - ε), Zf τ y t = Rp τ y t := by
  intro t ht
  unfold Zf
  split_ifs with hle
  · have := h.eps_pos
    exact congrArg Prod.fst (y_eq_Rp h t ⟨ht, by linarith⟩)
  · rfl

lemma Zf_sol (h : ArcData τ ε y) : ∀ t ∈ Ioo (-ε) (2 * τ + ε), IsSolAt (Zf τ y) t := by
  intro t ht
  have := h.eps_pos; have := h.tau_pos
  by_cases ht' : t < τ + ε
  · have he : y =ᶠ[𝓝 t] Zf τ y := by
      filter_upwards [Ioo_mem_nhds ht.1 ht'] with s hs
      exact (Zf_eq_y h s hs).symm
    exact isSolAt_congr he (h.sol t ⟨ht.1, ht'⟩)
  · have ht'' : τ - ε < t := by linarith
    have he : Rp τ y =ᶠ[𝓝 t] Zf τ y := by
      filter_upwards [Ioi_mem_nhds ht''] with s hs
      exact (Zf_eq_Rp h s hs).symm
    exact isSolAt_congr he (Rp_sol h t ⟨ht'', ht.2⟩)

lemma lift_Zf_zero (h : ArcData τ ε y) : lift (Zf τ y) 0 = lift y 0 := by
  have := h.eps_pos; have := h.tau_pos
  apply lift_congr
  filter_upwards [Ioo_mem_nhds (show -ε < 0 by linarith) (show (0:ℝ) < τ + ε by linarith)] with s hs
  exact Zf_eq_y h s hs

lemma lift_Zf_two (h : ArcData τ ε y) : lift (Zf τ y) (2 * τ) = lift (Rp τ y) (2 * τ) := by
  have := h.eps_pos; have := h.tau_pos
  apply lift_congr
  filter_upwards [Ioi_mem_nhds (show τ - ε < 2 * τ by linarith)] with s hs
  exact Zf_eq_Rp h s hs

lemma Zf_eq_Sh (h : ArcData τ ε y) :
    ∀ t ∈ Ioo (2 * τ - ε) (2 * τ + ε), lift (Zf τ y) t = lift (Shn τ 1 (Zf τ y)) t := by
  have := h.eps_pos; have := h.tau_pos
  refine sol_unique (t₀ := 2 * τ) (fun t ht => Zf_sol h t ⟨by linarith [ht.1], ht.2⟩)
    (fun t ht => isSolAt_Shn τ 1 (Zf_sol h _ ⟨by push_cast; linarith [ht.1], by push_cast; linarith [ht.2]⟩))
    ⟨by linarith, by linarith⟩ ?_
  rw [lift_Zf_two h, lift_Shn, lift_Rp]
  simp only [Int.cast_one, mul_one, sub_self]
  rw [lift_Zf_zero h]
  simp only [sg, Int.not_even_one, if_false]
  have hr : ∀ k : Fin 3, (rot ^ (-1 : ℤ)) k = rot.symm k := fun k => by simp
  simp only [hr, Prod.mk.injEq]
  constructor
  · funext k; fin_cases k
    · simp [lift, h.i1]
    · simp [lift, h.i0]
    · simp [lift, h.i1]
  · funext k; fin_cases k
    · simp [lift, h.i2]
    · simp [lift]
    · simp [lift, h.i2]

end Figure8

-- ===== Core5 =====

open ComplexConjugate Set Filter Topology

namespace Figure8

variable {τ ε : ℝ} {y : ℝ → Fin 3 → ℂ}

lemma floor_bounds (hτ : 0 < τ) (t : ℝ) :
    2 * τ * ⌊t / (2 * τ)⌋ ≤ t ∧ t < 2 * τ * (⌊t / (2 * τ)⌋ + 1) := by
  have h2 : 0 < 2 * τ := by positivity
  have a := Int.floor_le (t / (2 * τ))
  have b := Int.lt_floor_add_one (t / (2 * τ))
  constructor
  · have := mul_le_mul_of_nonneg_left a h2.le
    rwa [mul_div_cancel₀ _ h2.ne'] at this
  · have := mul_lt_mul_of_pos_left b h2
    rwa [mul_div_cancel₀ _ h2.ne'] at this

lemma floor_eq_of (hτ : 0 < τ) {t : ℝ} {n : ℤ} (h1 : 2 * τ * n ≤ t) (h2 : t < 2 * τ * (n + 1)) :
    ⌊t / (2 * τ)⌋ = n := by
  have h2τ : 0 < 2 * τ := by positivity
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ h2τ]; linarith
  · rw [div_lt_iff₀ h2τ]; linarith

lemma Shn_zero (τ : ℝ) (W : ℝ → Fin 3 → ℂ) : Shn τ 0 W = W := by
  funext t k; simp [Shn, sg]

lemma Q_eventually (h : ArcData τ ε y) (t : ℝ) :
    Qf τ y =ᶠ[𝓝 t] Shn τ ⌊t / (2 * τ)⌋ (Zf τ y) := by
  have hτ := h.tau_pos; have hε := h.eps_pos
  set n := ⌊t / (2 * τ)⌋ with hn
  obtain ⟨b1, b2⟩ := floor_bounds hτ t
  rcases b1.lt_or_eq with hlt | heq
  · filter_upwards [Ioo_mem_nhds hlt b2] with s hs
    simp only [Qf]
    rw [floor_eq_of hτ hs.1.le hs.2]
  · set δ := min ε (2 * τ)
    have hδ : 0 < δ := lt_min hε (by positivity)
    have hlo : t - δ < t := by linarith
    filter_upwards [Ioo_mem_nhds hlo b2] with s hs
    simp only [Qf]
    by_cases hst : t ≤ s
    · rw [floor_eq_of hτ (n := n) (heq.le.trans hst) hs.2]
    · push_neg at hst
      have hfl : ⌊s / (2 * τ)⌋ = n - 1 := by
        apply floor_eq_of hτ
        · push_cast
          have : δ ≤ 2 * τ := min_le_right _ _
          nlinarith [hs.1]
        · push_cast; linarith
      rw [hfl]
      -- Shn (n-1) Z s = Shn (n-1) (Shn 1 Z) s = Shn n Z s
      have e2 : Shn τ n (Zf τ y) = Shn τ (n - 1) (Shn τ 1 (Zf τ y)) := by
        rw [Shn_one_Shn]; simp
      rw [e2]
      funext k
      simp only [Shn]
      congr 1
      have hu : s - 2 * τ * ((n - 1 : ℤ) : ℝ) ∈ Ioo (2 * τ - ε) (2 * τ + ε) := by
        push_cast
        have : δ ≤ ε := min_le_left _ _
        constructor <;> nlinarith [hs.1]
      exact congrFun (congrArg Prod.fst (Zf_eq_Sh h _ hu)) _

lemma Q_sol (h : ArcData τ ε y) (t : ℝ) : IsSolAt (Qf τ y) t := by
  have hτ := h.tau_pos; have hε := h.eps_pos
  obtain ⟨b1, b2⟩ := floor_bounds hτ t
  refine isSolAt_congr (Q_eventually h t).symm (isSolAt_Shn τ _ (Zf_sol h _ ⟨?_, ?_⟩)) <;>
    nlinarith

lemma Q_add (h : ArcData τ ε y) (t : ℝ) (k : Fin 3) :
    Qf τ y (t + 2 * τ) k = -conj (Qf τ y t (rot.symm k)) := by
  have hτ := h.tau_pos
  have hfl : ⌊(t + 2 * τ) / (2 * τ)⌋ = ⌊t / (2 * τ)⌋ + 1 := by
    rw [show (t + 2 * τ) / (2 * τ) = t / (2 * τ) + 1 by field_simp, Int.floor_add_one]
  simp only [Qf, Shn, hfl, sg_succ]
  have e1 : t + 2 * τ - 2 * τ * ((⌊t / (2 * τ)⌋ + 1 : ℤ) : ℝ) = t - 2 * τ * (⌊t / (2 * τ)⌋ : ℝ) := by
    push_cast; ring
  have e2 : (rot ^ (-(⌊t / (2 * τ)⌋ + 1))) k = (rot ^ (-⌊t / (2 * τ)⌋)) (rot.symm k) := by
    rw [show rot.symm k = (rot ^ (-1 : ℤ)) k by simp, ← Equiv.Perm.mul_apply, ← zpow_add]
    congr 2; ring
  rw [e1, e2]

lemma Q_add_fun (h : ArcData τ ε y) :
    (fun t => Qf τ y (t + 2 * τ)) = fun t k => -conj ((fun t k => Qf τ y t (rot.symm k)) t k) := by
  funext t k; exact Q_add h t k

lemma lift_Q_add (h : ArcData τ ε y) (t : ℝ) :
    lift (Qf τ y) (t + 2 * τ) = (fun k => -conj ((lift (Qf τ y) t).1 (rot.symm k)),
      fun k => -conj ((lift (Qf τ y) t).2 (rot.symm k))) := by
  rw [← lift_shift, Q_add_fun h, lift_neg (fun t k => conj ((fun t k => Qf τ y t (rot.symm k)) t k)),
    lift_conj, lift_perm]

lemma lift_Q_Z (h : ArcData τ ε y) : ∀ t ∈ Icc 0 (2 * τ), lift (Qf τ y) t = lift (Zf τ y) t := by
  intro t ht
  have hτ := h.tau_pos
  rw [lift_congr (Q_eventually h t)]
  rcases ht.2.lt_or_eq with hlt | heq
  · rw [floor_eq_of hτ (n := 0) (by simpa using ht.1) (by simpa using hlt), Shn_zero]
  · have hε := h.eps_pos
    rw [floor_eq_of hτ (n := 1) (by simp [heq]) (by rw [heq]; push_cast; linarith)]
    exact (Zf_eq_Sh h t ⟨by linarith, by linarith⟩).symm

lemma sol_unique_global {y z : ℝ → Fin 3 → ℂ} (hy : ∀ t, IsSolAt y t) (hz : ∀ t, IsSolAt z t)
    {t₀ : ℝ} (h0 : lift y t₀ = lift z t₀) (t : ℝ) : lift y t = lift z t := by
  have := sol_unique (a := -(|t| + |t₀| + 1)) (b := |t| + |t₀| + 1) (fun s _ => hy s) (fun s _ => hz s)
    (t₀ := t₀) ⟨by linarith [neg_abs_le t₀, abs_nonneg t], by linarith [le_abs_self t₀, abs_nonneg t]⟩ h0
  exact this t ⟨by linarith [neg_abs_le t, abs_nonneg t₀], by linarith [le_abs_self t, abs_nonneg t₀]⟩

lemma Q_odd (h : ArcData τ ε y) (t : ℝ) : Qf τ y (-t) 0 = -Qf τ y t 0 := by
  have hτ := h.tau_pos; have hε := h.eps_pos
  set W : ℝ → Fin 3 → ℂ := fun s k => -((fun s k => (fun s => Qf τ y (0 - s)) s (sw12 k)) s k)
  have hW : ∀ s, IsSolAt W s := fun s =>
    isSolAt_neg (isSolAt_perm sw12 (isSolAt_reflect 0 (Q_sol h _)))
  have h0 : lift W 0 = lift (Qf τ y) 0 := by
    simp only [W]
    rw [lift_neg (fun s k => (fun s => Qf τ y (0 - s)) s (sw12 k)), lift_perm, lift_reflect]
    simp only [sub_zero]
    have hz : lift (Qf τ y) 0 = lift y 0 := by
      rw [lift_Q_Z h 0 ⟨le_rfl, by linarith⟩, lift_Zf_zero h]
    rw [hz]
    simp only [lift, Prod.mk.injEq]
    constructor
    · funext k; fin_cases k
      · simp [h.i0]
      · simp [h.i1]
      · simp [h.i1]
    · funext k; fin_cases k
      · simp
      · simp [h.i2]
      · simp [h.i2]
  have := congrArg Prod.fst (sol_unique_global hW (Q_sol h) h0 t)
  have := congrFun this 0
  simp only [W, lift, zero_sub, sw12_0] at this
  linear_combination -this

end Figure8

-- ===== Core6 =====

open ComplexConjugate Set Filter Topology

namespace Figure8

variable {τ ε : ℝ} {y : ℝ → Fin 3 → ℂ}

lemma Q_add4 (h : ArcData τ ε y) (t : ℝ) (k : Fin 3) :
    Qf τ y (t + 4 * τ) k = Qf τ y t (rot k) := by
  rw [show t + 4 * τ = (t + 2 * τ) + 2 * τ by ring, Q_add h, Q_add h]
  simp only [map_neg, Complex.conj_conj, neg_neg]
  congr 1
  fin_cases k <;> rfl

lemma Q_add6 (h : ArcData τ ε y) (t : ℝ) :
    Qf τ y (t + 6 * τ) 0 = -conj (Qf τ y t 0) := by
  rw [show t + 6 * τ = (t + 4 * τ) + 2 * τ by ring, Q_add h, Q_add4 h]
  rfl

lemma Q_add12 (h : ArcData τ ε y) (t : ℝ) : Qf τ y (t + 12 * τ) 0 = Qf τ y t 0 := by
  rw [show t + 12 * τ = ((t + 4 * τ) + 4 * τ) + 4 * τ by ring, Q_add4 h, Q_add4 h, Q_add4 h]
  rfl

lemma chor_eq (h : ArcData τ ε y) :
    choreography 3 (fun t => Qf τ y t 0) (12 * τ) = Qf τ y := by
  funext t k
  simp only [choreography]
  fin_cases k
  · simp
  · simp only [Fin.mk_one, Fin.val_one, Nat.cast_one, one_mul, Nat.cast_ofNat]
    rw [show t + 12 * τ / 3 = t + 4 * τ by ring, Q_add4 h]; rfl
  · simp only [Fin.reduceFinMk, Fin.val_two, Nat.cast_ofNat]
    rw [show t + 2 * (12 * τ) / 3 = (t + 4 * τ) + 4 * τ by ring, Q_add4 h, Q_add4 h]; rfl

lemma Q_isSolution (h : ArcData τ ε y) : IsSolution (choreography 3 (fun t => Qf τ y t 0) (12 * τ)) := by
  rw [chor_eq h]
  refine ⟨fun t i j hij => (Q_sol h t).1 i j hij, fun i => ?_, fun t i => (Q_sol h t).2.2 i⟩
  rw [contDiff_iff_contDiffAt]
  exact fun t => (Q_sol h t).2.1 i

/-! ### the six pieces of the right lobe -/

lemma lift_Q_y (h : ArcData τ ε y) : ∀ s ∈ Icc 0 τ, lift (Qf τ y) s = lift y s := by
  intro s hs
  have hτ := h.tau_pos; have hε := h.eps_pos
  rw [lift_Q_Z h s ⟨hs.1, by linarith [hs.2]⟩]
  apply lift_congr
  filter_upwards [Ioo_mem_nhds (show -ε < s by linarith [hs.1]) (show s < τ + ε by linarith [hs.2])]
    with u hu
  exact Zf_eq_y h u hu

lemma lift_Q_refl (h : ArcData τ ε y) : ∀ s ∈ Icc 0 τ, lift (Qf τ y) (2 * τ - s) =
    (fun k => conj ((lift y s).1 (sw01 k)), fun k => -conj ((lift y s).2 (sw01 k))) := by
  intro s hs
  have hτ := h.tau_pos; have hε := h.eps_pos
  rw [lift_Q_Z h _ ⟨by linarith [hs.2], by linarith [hs.1]⟩]
  have : lift (Zf τ y) (2 * τ - s) = lift (Rp τ y) (2 * τ - s) := by
    apply lift_congr
    filter_upwards [Ioi_mem_nhds (show τ - ε < 2 * τ - s by linarith [hs.2])] with u hu
    exact Zf_eq_Rp h u hu
  rw [this, lift_Rp, show 2 * τ - (2 * τ - s) = s by ring]

end Figure8

-- ===== Shape =====

open ComplexConjugate Set Filter Topology

namespace Figure8

variable {τ ε : ℝ} {y : ℝ → Fin 3 → ℂ}

/-- sign conditions on the fundamental arc that force the right lobe -/
structure LobeData (τ : ℝ) (y : ℝ → Fin 3 → ℂ) : Prop where
  s0 : ∀ s ∈ Ioc 0 τ, 0 < (y s 0).re
  s1 : ∀ s ∈ Icc 0 τ, 0 < (y s 1).re
  s2 : ∀ s ∈ Icc 0 τ, (y s 2).re < 0
  a0 : ∀ s ∈ Ioc 0 τ, (conj (y s 0) * deriv (fun u => y u 0) s).im < 0
  a1 : ∀ s ∈ Icc 0 τ, (conj (y s 1) * deriv (fun u => y u 1) s).im < 0
  a2 : ∀ s ∈ Icc 0 τ, 0 < (conj (y s 2) * deriv (fun u => y u 2) s).im

lemma lobe_point (h : ArcData τ ε y) (hl : LobeData τ y) {t : ℝ} (ht : t ∈ Ioo 0 (6 * τ)) :
    0 < ((lift (Qf τ y) t).1 0).re ∧ (conj ((lift (Qf τ y) t).1 0) * (lift (Qf τ y) t).2 0).im < 0 := by
  have hτ := h.tau_pos
  have hy := lift_Q_y h
  have hr := lift_Q_refl h
  have hadd := lift_Q_add h
  -- shorthand for y-data
  have ly : ∀ s k, (lift y s).1 k = y s k := fun _ _ => rfl
  have ly' : ∀ s k, (lift y s).2 k = deriv (fun u => y u k) s := fun _ _ => rfl
  rcases le_or_gt t τ with h1 | h1
  · -- (0, τ]
    rw [hy t ⟨ht.1.le, h1⟩, ly, ly']
    exact ⟨hl.s0 t ⟨ht.1, h1⟩, hl.a0 t ⟨ht.1, h1⟩⟩
  rcases le_or_gt t (2 * τ) with h2 | h2
  · -- [τ, 2τ]
    have hs : 2 * τ - t ∈ Icc 0 τ := ⟨by linarith, by linarith⟩
    have e := hr _ hs
    rw [show 2 * τ - (2 * τ - t) = t by ring] at e
    rw [e]
    simp only [ly, ly', sw01_0]
    have a := hl.s1 _ hs
    have b := hl.a1 _ hs
    refine ⟨by simpa using a, ?_⟩
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im] at b ⊢
    linarith
  rcases le_or_gt t (3 * τ) with h3 | h3
  · -- [2τ, 3τ]: t = s + 2τ
    have hs : t - 2 * τ ∈ Icc 0 τ := ⟨by linarith, by linarith⟩
    have e := hadd (t - 2 * τ)
    rw [sub_add_cancel] at e
    rw [e, hy _ hs]
    simp only [ly, ly', rots_0]
    have a := hl.s2 _ hs
    have b := hl.a2 _ hs
    refine ⟨by simp; linarith, ?_⟩
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im] at b ⊢
    linarith
  rcases le_or_gt t (4 * τ) with h4 | h4
  · -- [3τ, 4τ]: t = (2τ - s) + 2τ
    have hs : 4 * τ - t ∈ Icc 0 τ := ⟨by linarith, by linarith⟩
    have e := hadd (2 * τ - (4 * τ - t))
    rw [show 2 * τ - (4 * τ - t) + 2 * τ = t by ring] at e
    rw [e, hr _ hs]
    simp only [ly, ly', rots_0, sw01_2]
    have a := hl.s2 _ hs
    have b := hl.a2 _ hs
    refine ⟨by simp; linarith, ?_⟩
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im] at b ⊢
    linarith
  rcases le_or_gt t (5 * τ) with h5 | h5
  · -- [4τ, 5τ]: t = (s + 2τ) + 2τ
    have hs : t - 4 * τ ∈ Icc 0 τ := ⟨by linarith, by linarith⟩
    have e := hadd (t - 4 * τ + 2 * τ)
    rw [show t - 4 * τ + 2 * τ + 2 * τ = t by ring, hadd (t - 4 * τ), hy _ hs] at e
    rw [e]
    simp only [ly, ly', rots_0, rots_2]
    have a := hl.s1 _ hs
    have b := hl.a1 _ hs
    refine ⟨by simpa using a, ?_⟩
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
      neg_neg] at b ⊢
    linarith
  · -- (5τ, 6τ): t = ((2τ - s) + 2τ) + 2τ
    have hs : 6 * τ - t ∈ Ioc 0 τ := ⟨by linarith [ht.2], by linarith⟩
    have hs' : 6 * τ - t ∈ Icc 0 τ := ⟨hs.1.le, hs.2⟩
    have e := hadd (2 * τ - (6 * τ - t) + 2 * τ)
    rw [show 2 * τ - (6 * τ - t) + 2 * τ + 2 * τ = t by ring, hadd (2 * τ - (6 * τ - t)),
      hr _ hs'] at e
    rw [e]
    simp only [ly, ly', rots_0, rots_2, sw01_1]
    have a := hl.s0 _ hs
    have b := hl.a0 _ hs
    refine ⟨by simpa using a, ?_⟩
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.neg_re, Complex.neg_im,
      neg_neg] at b ⊢
    linarith

end Figure8

namespace Figure8

variable {τ ε : ℝ} {y : ℝ → Fin 3 → ℂ}

lemma injOn_of_angle {x : ℝ → ℂ} {a b : ℝ}
    (hd : ∀ t ∈ Ioo a b, HasDerivAt x (deriv x t) t)
    (hre : ∀ t ∈ Ioo a b, 0 < (x t).re)
    (hang : ∀ t ∈ Ioo a b, (conj (x t) * deriv x t).im < 0) : InjOn x (Ioo a b) := by
  set σ : ℝ → ℝ := fun t => (x t).im / (x t).re
  have hσ : ∀ t ∈ Ioo a b, HasDerivAt σ
      (((deriv x t).im * (x t).re - (x t).im * (deriv x t).re) / (x t).re ^ 2) t := by
    intro t ht
    have h1 : HasDerivAt (fun t => (x t).re) (deriv x t).re t := by
      exact (Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd t ht) :)
    have h2 : HasDerivAt (fun t => (x t).im) (deriv x t).im t := by
      exact (Complex.imCLM.hasFDerivAt.comp_hasDerivAt t (hd t ht) :)
    exact h2.div h1 (hre t ht).ne'
  have hanti : StrictAntiOn σ (Ioo a b) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo a b)
    · exact fun t ht => (hσ t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      rw [(hσ t ht).deriv]
      have := hang t ht
      have hr := hre t ht
      simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at this
      apply div_neg_of_neg_of_pos _ (by positivity)
      linarith
  intro s hs t ht hst
  apply hanti.injOn hs ht
  simp only [σ, hst]

theorem figure_eight_of_arc (h : ArcData τ ε y) (hl : LobeData τ y) :
    IsFigureEight 3 (fun t => Qf τ y t 0) (12 * τ) := by
  have hτ := h.tau_pos
  have hd : ∀ t, HasDerivAt (fun t => Qf τ y t 0) ((lift (Qf τ y) t).2 0) t := fun t =>
    (((Q_sol h t).2.1 0).differentiableAt (by norm_num)).hasDerivAt
  have hderiv : ∀ t, deriv (fun t => Qf τ y t 0) t = (lift (Qf τ y) t).2 0 := fun t => rfl
  refine ⟨by positivity, fun t => Q_add12 h t, Q_isSolution h, fun t => Q_odd h t, fun t => ?_,
    fun t ht => ?_, ?_⟩
  · rw [show t + 12 * τ / 2 = t + 6 * τ by ring]; exact Q_add6 h t
  · rw [show 12 * τ / 2 = 6 * τ by ring] at ht
    exact (lobe_point h hl ht).1
  · rw [show 12 * τ / 2 = 6 * τ by ring]
    apply injOn_of_angle (fun t _ => by rw [hderiv]; exact hd t)
    · exact fun t ht => (lobe_point h hl ht).1
    · intro t ht; rw [hderiv]; exact (lobe_point h hl ht).2

end Figure8

-- ===== Main6 =====

open ComplexConjugate Set Figure8 Metric

namespace Fig8C

noncomputable def yz (z : Fin 4 → ℝ) : ℝ → Fin 3 → ℂ := fun s => (αz z s).1

lemma Icc_dom {s : ℝ} (hs : s ∈ Icc 0 τ0) : s ∈ Ioo (-(3/4) : ℝ) (3/4) :=
  ⟨by linarith [hs.1], by linarith [hs.2, τ0_lt]⟩

lemma deriv_yz {z : Fin 4 → ℝ} {s : ℝ} (hs : s ∈ Ioo (-(3/4) : ℝ) (3/4)) (i : Fin 3) :
    deriv (fun u => yz z u i) s = (αz z s).2 i :=
  (dpos (αzD z) hs i).deriv

lemma tk_zero : tk 0 = 0 := by simp [tk]

lemma tk_mono {j k : ℕ} (h : j ≤ k) : tk j ≤ tk k := by
  unfold tk
  have : (j : ℝ) ≤ k := by exact_mod_cast h
  nlinarith [hh_pos]

lemma cover {s : ℝ} (hs : s ∈ Icc 0 τ0) : ∃ j < 10, s ∈ Icc (tk j) (tk (j + 1)) := by
  have hc : 0 < 40 * hh := by have := hh_pos; positivity
  set n := ⌊s / (40 * hh)⌋₊ with hn
  have h1 : (n : ℝ) ≤ s / (40 * hh) := Nat.floor_le (div_nonneg hs.1 hc.le)
  have h2 : s / (40 * hh) < n + 1 := Nat.lt_floor_add_one _
  rw [le_div_iff₀ hc] at h1
  rw [div_lt_iff₀ hc] at h2
  refine ⟨min n 9, by omega, ?_, ?_⟩
  · unfold tk
    have : ((min n 9 : ℕ) : ℝ) ≤ n := by exact_mod_cast min_le_left _ _
    nlinarith [hh_pos]
  · rcases le_total n 9 with h | h
    · rw [min_eq_left h]; unfold tk; push_cast; nlinarith
    · rw [min_eq_right h]; show s ≤ tk 10; rw [tk10]; exact hs.2

lemma CH_all {j : ℕ} {B : St} (h : CH j B = true) : allChk B = true := by
  unfold CH at h
  split_ifs at h
  · unfold chkNear at h; simp only [Bool.and_eq_true] at h; exact h.1.1
  · unfold chkFar at h; simp only [Bool.and_eq_true] at h; exact h.1.1

lemma box_at (hc : Cert) {z : Fin 4 → ℝ} (hz : z ∈ closedBall zc rr) {s : ℝ} (hs : s ∈ Icc 0 τ0) :
    ∃ B, allChk B = true ∧ okSt B = true ∧ St.mem (αz z s) B := by
  obtain ⟨j, hj, hsj⟩ := cover hs
  obtain ⟨B, h1, h2, h3⟩ := (box_chain hc hz 10 le_rfl).2 j hj s hsj
  exact ⟨B, CH_all h1, h2, h3⟩

lemma near_box (hc : Cert) {z : Fin 4 → ℝ} (hz : z ∈ closedBall zc rr) {s : ℝ}
    (hs : s ∈ Icc 0 (tk 2)) : ∃ B, chkNear B = true ∧ okSt B = true ∧ St.mem (αz z s) B := by
  have hb := (box_chain hc hz 10 le_rfl).2
  rcases le_total s (tk 1) with h | h
  · obtain ⟨B, h1, h2, h3⟩ := hb 0 (by norm_num) s ⟨by rw [tk_zero]; exact hs.1, h⟩
    exact ⟨B, h1, h2, h3⟩
  · obtain ⟨B, h1, h2, h3⟩ := hb 1 (by norm_num) s ⟨h, hs.2⟩
    exact ⟨B, h1, h2, h3⟩

lemma far_box (hc : Cert) {z : Fin 4 → ℝ} (hz : z ∈ closedBall zc rr) {s : ℝ}
    (hs : s ∈ Icc 0 τ0) (h2 : tk 2 < s) : ∃ B, chkFar B = true ∧ okSt B = true ∧ St.mem (αz z s) B := by
  obtain ⟨j, hj, hsj⟩ := cover hs
  obtain ⟨B, h1, h3, h4⟩ := (box_chain hc hz 10 le_rfl).2 j hj s hsj
  have hj2 : ¬ j < 2 := fun h => by
    have := tk_mono (show j + 1 ≤ 2 by omega); linarith [hsj.2]
  refine ⟨B, ?_, h3, h4⟩
  unfold CH at h1; rw [if_neg hj2] at h1; exact h1

/-! ### separation on a neighbourhood of `[0, τ0]` -/

noncomputable def gmin (x : PS) : ℝ :=
  min (min ‖x.1 1 - x.1 0‖ ‖x.1 2 - x.1 0‖) ‖x.1 2 - x.1 1‖

lemma sep_of_gmin {x : PS} (h : 1 / 2 < gmin x) : Sep (1 / 2) x.1 := by
  unfold gmin at h
  simp only [lt_min_iff] at h
  obtain ⟨⟨a, b⟩, c⟩ := h
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij <;> simp only [Fin.zero_eta, Fin.mk_one,
    Fin.reduceFinMk] <;> first
    | linarith
    | (rw [norm_sub_rev]; linarith)

lemma gmin_of_sep {x : PS} (h : ∀ i j, i ≠ j → 1 / 2 < ‖x.1 j - x.1 i‖) : 1 / 2 < gmin x := by
  unfold gmin
  simp only [lt_min_iff]
  exact ⟨⟨h 0 1 (by decide), h 0 2 (by decide)⟩, h 1 2 (by decide)⟩

lemma sep_nbhd (hc : Cert) {z : Fin 4 → ℝ} (hz : z ∈ closedBall zc rr) :
    ∃ ε > 0, ∀ t ∈ Ioo (-ε) (τ0 + ε), t ∈ Ioo (-(3/4) : ℝ) (3/4) ∧ Sep (1 / 2) (αz z t).1 := by
  have hcont : ContinuousOn (αz z) (Ioo (-(3/4) : ℝ) (3/4)) := fun t ht =>
    (αzD z t ht).continuousAt.continuousWithinAt
  have hg : Continuous gmin := by unfold gmin; fun_prop
  have hU : IsOpen (Ioo (-(3/4) : ℝ) (3/4) ∩ (gmin ∘ αz z) ⁻¹' Ioi (1 / 2)) :=
    (hg.comp_continuousOn hcont).isOpen_inter_preimage isOpen_Ioo isOpen_Ioi
  have hsub : Icc 0 τ0 ⊆ Ioo (-(3/4) : ℝ) (3/4) ∩ (gmin ∘ αz z) ⁻¹' Ioi (1 / 2) := by
    intro s hs
    obtain ⟨B, -, hok, hm⟩ := box_at hc hz hs
    exact ⟨Icc_dom hs, gmin_of_sep (okSt_sep hm hok)⟩
  obtain ⟨δ, hδ, hth⟩ := isCompact_Icc.exists_thickening_subset_open hU hsub
  refine ⟨δ, hδ, fun t ht => ?_⟩
  have : t ∈ thickening δ (Icc 0 τ0) := by
    rw [Metric.mem_thickening_iff]
    by_cases h1 : t ≤ 0
    · exact ⟨0, ⟨le_rfl, τ0_pos.le⟩, by rw [Real.dist_eq, abs_of_nonpos (by linarith)]; linarith [ht.1]⟩
    by_cases h2 : τ0 ≤ t
    · exact ⟨τ0, ⟨τ0_pos.le, le_rfl⟩, by rw [Real.dist_eq, abs_of_nonneg (by linarith)]; linarith [ht.2]⟩
    · exact ⟨t, ⟨by linarith, by linarith⟩, by simpa using hδ⟩
  obtain ⟨h1, h2⟩ := hth this
  exact ⟨h1, sep_of_gmin h2⟩

/-! ### the arc data -/

lemma Fz_eqs {z : Fin 4 → ℝ} (hF : Fz z = 0) :
    ((αz z τ0).1 0 - (αz z τ0).1 1).re = 0 ∧ ((αz z τ0).1 0 + (αz z τ0).1 1).im = 0 ∧
    ((αz z τ0).2 0 + (αz z τ0).2 1).re = 0 ∧ ((αz z τ0).2 0 - (αz z τ0).2 1).im = 0 := by
  have e0 := congrFun hF 0
  have e1 := congrFun hF 1
  have e2 := congrFun hF 2
  have e3 := congrFun hF 3
  simp only [Fz, Gs] at e0 e1 e2 e3
  exact ⟨e0, e1, e2, e3⟩

theorem arc (hc : Cert) {z : Fin 4 → ℝ} (hz : z ∈ closedBall zc rr) (hF : Fz z = 0) {ε : ℝ}
    (hε : 0 < ε) (hsep : ∀ t ∈ Ioo (-ε) (τ0 + ε), t ∈ Ioo (-(3/4) : ℝ) (3/4) ∧ Sep (1 / 2) (αz z t).1) :
    ArcData τ0 ε (yz z) := by
  have hτ : τ0 ∈ Ioo (-(3/4) : ℝ) (3/4) := Icc_dom ⟨τ0_pos.le, le_rfl⟩
  have h0 : (0 : ℝ) ∈ Ioo (-(3/4) : ℝ) (3/4) := by norm_num
  obtain ⟨a, b, c, d⟩ := Fz_eqs hF
  obtain ⟨cq, cv⟩ := com_zero z (t := τ0) ⟨τ0_pos, τ0_lt⟩
  rw [Fin.sum_univ_three] at cq cv
  have cqi := congrArg Complex.im cq
  have cvr := congrArg Complex.re cv
  simp only [Complex.add_im, Complex.add_re, Complex.zero_im, Complex.zero_re] at cqi cvr
  simp only [Complex.sub_re, Complex.add_im, Complex.add_re, Complex.sub_im] at a b c d
  refine ⟨τ0_pos, hε, fun t ht => ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · obtain ⟨hd, hs⟩ := hsep t ht
    exact isSolAt_of_R (by norm_num) (αzD z) hd hs
  · simp [yz, αz0, Xs]
  · simp [yz, αz0, Xs]
  · rw [deriv_yz h0, deriv_yz h0, αz0]; rfl
  · simp only [yz]
    apply Complex.ext <;> simp <;> linarith
  · simp only [yz]
    apply Complex.ext <;> simp <;> linarith
  · rw [deriv_yz hτ, deriv_yz hτ]
    apply Complex.ext <;> simp <;> linarith
  · rw [deriv_yz hτ]
    apply Complex.ext <;> simp <;> linarith

/-! ### the lobe data -/

lemma imc_mem {q v : ℂ} {Q V : P2} (hq : P2.mem q Q) (hv : P2.mem v V) :
    IV.mem (conj q * v).im (imcI Q V) := by
  rw [imc_eq]; exact IV.sub_mem (IV.mul_mem hq.1 hv.2) (IV.mul_mem hq.2 hv.1)

lemma IV.mem_sub' {x : ℝ} {a b : IV} (h : a.sub' b = true) (hx : IV.mem x a) : IV.mem x b := by
  unfold IV.sub' at h; simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨(toR_le h.1).trans hx.1, hx.2.trans (toR_le h.2)⟩

lemma P2.mem_sub' {x : ℂ} {a b : P2} (h : a.sub' b = true) (hx : P2.mem x a) : P2.mem x b := by
  unfold P2.sub' at h; simp only [Bool.and_eq_true] at h
  exact ⟨IV.mem_sub' h.1 hx.1, IV.mem_sub' h.2 hx.2⟩

lemma Vlit_pos : 0 < Vlit.x.lo := by decide
lemma VJ_neg : (imcI Vlit Jlit).hi < 0 := by decide +kernel

lemma accel_Xs (z : Fin 4 → ℝ) : accel (Xs z).1 0 = 0 := by
  rw [accel_0]
  simp only [Xs]
  simp [norm_neg]
  ring

lemma ne_of_box {x : PS} {B : St} (hx : St.mem x B) (h : okSt B = true) :
    ∀ i j, i ≠ j → x.1 i ≠ x.1 j := fun i j hij e => by
  have := okSt_sep hx h i j hij
  rw [e, sub_self, norm_zero] at this; norm_num at this

theorem lobe (hc : Cert) {z : Fin 4 → ℝ} (hz : z ∈ closedBall zc rr) : LobeData τ0 (yz z) := by
  -- near-zero part for body 0
  have hnear : ∀ t ∈ Ioc 0 (tk 2), 0 < ((αz z t).1 0).re ∧
      (conj ((αz z t).1 0) * (αz z t).2 0).im < 0 := by
    have hT : ∀ s ∈ Icc 0 (tk 2), s ∈ Icc 0 τ0 := fun s hs =>
      ⟨hs.1, hs.2.trans (by rw [← tk10]; exact tk_mono (by norm_num))⟩
    apply near_zero (q := fun s => (αz z s).1 0) (v := fun s => (αz z s).2 0)
      (a := fun s => accel (αz z s).1 0) (j := fun s => jerk (αz z s).1 (αz z s).2 0)
    · intro s hs; exact dpos (αzD z) (Icc_dom (hT s hs)) 0
    · intro s hs
      obtain ⟨B, -, hok, hm⟩ := near_box hc hz hs
      have := dvel (αzD z) (Icc_dom (hT s hs)) 0
      rwa [accelR_eq (okSt_Sep hm hok) (by norm_num)] at this
    · intro s hs
      obtain ⟨B, -, hok, hm⟩ := near_box hc hz hs
      exact hasDerivAt_accel (γ := fun u => (αz z u).1) (dposv (αzD z) (Icc_dom (hT s hs)))
        (ne_of_box hm hok) 0
    · simp [αz0, Xs]
    · simp only [αz0]; exact accel_Xs z
    · intro s hs
      obtain ⟨B, hn, -, hm⟩ := near_box hc hz hs
      unfold chkNear at hn; simp only [Bool.and_eq_true] at hn
      have := (P2.mem_sub' hn.1.2 hm.2.2.2.1).1
      exact lt_of_lt_of_le (toR_pos Vlit_pos) this.1
    · intro s hs u hu
      obtain ⟨B, hn, -, hm⟩ := near_box hc hz hs
      obtain ⟨B', hn', hok', hm'⟩ := near_box hc hz hu
      unfold chkNear at hn hn'; simp only [Bool.and_eq_true] at hn hn'
      have hv := P2.mem_sub' hn.1.2 hm.2.2.2.1
      have hj := P2.mem_sub' hn'.2 (jrk_mem hm' hok').1
      have : IV.mem _ (imcI Vlit Jlit) := IV.sub_mem (IV.mul_mem hv.1 hj.2) (IV.mul_mem hv.2 hj.1)
      have h0 := toR_lt VJ_neg
      rw [toR_zero] at h0
      exact lt_of_le_of_lt this.2 h0
  have hT0 : ∀ s ∈ Ioc 0 τ0, s ∈ Icc 0 τ0 := fun s hs => ⟨hs.1.le, hs.2⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    by_cases h2 : s ≤ tk 2
    · exact (hnear s ⟨hs.1, h2⟩).1
    · obtain ⟨B, hf, -, hm⟩ := far_box hc hz (hT0 s hs) (not_le.mp h2)
      unfold chkFar at hf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      exact lt_of_lt_of_le (toR_pos hf.1.2) hm.1.1.1
  · intro s hs
    obtain ⟨B, ha, -, hm⟩ := box_at hc hz hs
    unfold allChk at ha; simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    exact lt_of_lt_of_le (toR_pos ha.1.1.1) hm.2.1.1.1
  · intro s hs
    obtain ⟨B, ha, -, hm⟩ := box_at hc hz hs
    unfold allChk at ha; simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    exact lt_of_le_of_lt hm.2.2.1.1.2 (by have := toR_lt ha.1.1.2; simpa [toR] using this)
  · intro s hs
    rw [deriv_yz (Icc_dom (hT0 s hs))]
    by_cases h2 : s ≤ tk 2
    · exact (hnear s ⟨hs.1, h2⟩).2
    · obtain ⟨B, hf, -, hm⟩ := far_box hc hz (hT0 s hs) (not_le.mp h2)
      unfold chkFar at hf; simp only [Bool.and_eq_true, decide_eq_true_eq] at hf
      exact lt_of_le_of_lt (imc_mem hm.1 hm.2.2.2.1).2 (by have := toR_lt hf.2; simpa [toR] using this)
  · intro s hs
    rw [deriv_yz (Icc_dom hs)]
    obtain ⟨B, ha, -, hm⟩ := box_at hc hz hs
    unfold allChk at ha; simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    exact lt_of_le_of_lt (imc_mem hm.2.1 hm.2.2.2.2.1).2
      (by have := toR_lt ha.1.2; simpa [toR] using this)
  · intro s hs
    rw [deriv_yz (Icc_dom hs)]
    obtain ⟨B, ha, -, hm⟩ := box_at hc hz hs
    unfold allChk at ha; simp only [Bool.and_eq_true, decide_eq_true_eq] at ha
    exact lt_of_lt_of_le (toR_pos ha.2) (imc_mem hm.2.2.1 hm.2.2.2.2.2).1

theorem fig8_of_cert (hc : Cert) : ∃ x T, IsFigureEight 3 x T := by
  obtain ⟨z, hz, hF⟩ := exists_zero hc
  obtain ⟨ε, hε, hsep⟩ := sep_nbhd hc hz
  exact ⟨_, _, figure_eight_of_arc (arc hc hz hF hε hsep) (lobe hc hz)⟩

end Fig8C

-- ===== Cvx1 =====

/-! Planar convexity of a lobe: tangent angle and one-sidedness of tangent lines. -/


namespace Fig8Cvx

open ComplexConjugate Set Complex

/-- cross product `p × q = Im (conj p * q)` -/
def cr (p q : ℂ) : ℝ := (conj p * q).im

lemma cr_eq (p q : ℂ) : cr p q = p.re * q.im - p.im * q.re := by
  simp [cr, Complex.mul_im]; ring

lemma hasDerivAt_re' {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (h : HasDerivAt f f' s) :
    HasDerivAt (fun u => (f u).re) f'.re s :=
  (Complex.reCLM.hasFDerivAt.comp_hasDerivAt s h :)

lemma hasDerivAt_im' {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (h : HasDerivAt f f' s) :
    HasDerivAt (fun u => (f u).im) f'.im s :=
  (Complex.imCLM.hasFDerivAt.comp_hasDerivAt s h :)

lemma hasDerivAt_cr {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (c : ℂ) (h : HasDerivAt f f' s) :
    HasDerivAt (fun u => cr c (f u)) (cr c f') s := by
  have := ((hasDerivAt_im' h).const_mul c.re).sub ((hasDerivAt_re' h).const_mul c.im)
  simp only [cr_eq]
  exact this

lemma hasDerivAt_cr' {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (c : ℂ) (h : HasDerivAt f f' s) :
    HasDerivAt (fun u => cr (f u) c) (cr f' c) s := by
  have := ((hasDerivAt_re' h).mul_const c.im).sub ((hasDerivAt_im' h).mul_const c.re)
  simp only [cr_eq]
  exact this

/-- Hypotheses on a lobe `x : [0, L] → ℂ` traversed clockwise. -/
structure LobeHyp (x v a : ℝ → ℂ) (L : ℝ) : Prop where
  hL : 0 < L
  dx : ∀ s ∈ Icc 0 L, HasDerivAt x (v s) s
  dv : ∀ s ∈ Icc 0 L, HasDerivAt v (a s) s
  x0 : x 0 = 0
  xL : x L = 0
  re : ∀ s ∈ Ioo 0 L, 0 < (x s).re
  ang : ∀ s ∈ Ioo 0 L, cr (x s) (v s) < 0
  slit : ∀ s ∈ Icc 0 L, I * v s ∈ slitPlane
  curv : ∀ s ∈ Ioo 0 L, cr (v s) (a s) < 0
  v0re : 0 < (v 0).re
  v0im : 0 < (v 0).im
  vL : v L = -conj (v 0)

variable {x v a : ℝ → ℂ} {L : ℝ}

lemma v_ne (H : LobeHyp x v a L) {s : ℝ} (hs : s ∈ Icc 0 L) : v s ≠ 0 := by
  intro h0
  have := slitPlane_ne_zero (H.slit s hs)
  rw [h0, mul_zero] at this
  exact this rfl

/-- tangent angle -/
noncomputable def φ (v : ℝ → ℂ) (s : ℝ) : ℝ := arg (I * v s)

lemma phi_lt_pi (H : LobeHyp x v a L) {s : ℝ} (hs : s ∈ Icc 0 L) : φ v s < Real.pi := by
  have := H.slit s hs
  rw [mem_slitPlane_iff] at this
  exact arg_lt_pi_iff.2 (this.imp le_of_lt id)

lemma phi_gt (s : ℝ) : -Real.pi < φ v s := neg_pi_lt_arg _

lemma phi_anti (H : LobeHyp x v a L) : StrictAntiOn (φ v) (Icc 0 L) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc 0 L)
  · intro s hs
    have hv := (H.dv s hs).continuousAt
    have hIv : ContinuousAt (fun u => I * v u) s := (continuous_const_mul I).continuousAt.comp hv
    exact (ContinuousAt.comp (f := fun u => I * v u) (continuousAt_arg (H.slit s hs)) hIv).continuousWithinAt
  · intro s hs
    rw [interior_Icc] at hs
    have hs' : s ∈ Icc 0 L := Ioo_subset_Icc_self hs
    have hd := (((H.dv s hs').const_mul I).clog_real (H.slit s hs'))
    have hd2 := hasDerivAt_im' hd
    have e : (fun t => (log (I * v t)).im) = φ v := by funext t; simp [φ, log_im]
    rw [e] at hd2
    rw [hd2.deriv]
    have hv0 := v_ne H hs'
    rw [mul_div_mul_left _ _ I_ne_zero, div_im]
    have hc := H.curv s hs
    rw [cr_eq] at hc
    have hn : 0 < normSq (v s) := normSq_pos.2 hv0
    rw [← sub_div] at *
    rw [div_neg_iff]
    right
    exact ⟨by nlinarith [hc], hn⟩

lemma cr_I (p q : ℂ) : cr (I * p) (I * q) = cr p q := by
  simp only [cr_eq, mul_re, mul_im, I_re, I_im]; ring

lemma cr_sin (H : LobeHyp x v a L) {s t : ℝ} (hs : s ∈ Icc 0 L) (ht : t ∈ Icc 0 L) :
    cr (v t) (v s) = ‖v t‖ * ‖v s‖ * Real.sin (φ v s - φ v t) := by
  rw [← cr_I]
  have hA : I * v t ≠ 0 := mul_ne_zero I_ne_zero (v_ne H ht)
  have hB : I * v s ≠ 0 := mul_ne_zero I_ne_zero (v_ne H hs)
  have nA : ‖I * v t‖ = ‖v t‖ := by rw [norm_mul, norm_I, one_mul]
  have nB : ‖I * v s‖ = ‖v s‖ := by rw [norm_mul, norm_I, one_mul]
  have pA : 0 < ‖I * v t‖ := norm_pos_iff.2 hA
  have pB : 0 < ‖I * v s‖ := norm_pos_iff.2 hB
  rw [Real.sin_sub]
  simp only [φ]
  rw [sin_arg, sin_arg, cos_arg hA, cos_arg hB, ← nA, ← nB, cr_eq]
  field_simp

/-- generic: no interior maximum when the derivative, once nonnegative, stays positive -/
lemma no_int_max {h h' : ℝ → ℝ} {p q : ℝ} (hd : ∀ s ∈ Icc p q, HasDerivAt h (h' s) s)
    (hP : ∀ s1 ∈ Ioo p q, 0 ≤ h' s1 → ∀ s2 ∈ Ioc s1 q, 0 < h' s2) :
    ∀ s ∈ Ioo p q, h s < max (h p) (h q) := by
  intro s hs
  by_contra hcon
  push Not at hcon
  have hpq : p ≤ q := (hs.1.trans hs.2).le
  have hc : ContinuousOn h (Icc p q) := fun u hu => (hd u hu).continuousAt.continuousWithinAt
  have key : ∀ m ∈ Ioo p q, IsMaxOn h (Icc p q) m → False := by
    intro m hm hmx
    have hlm : IsLocalMax h m := hmx.isLocalMax (Icc_mem_nhds hm.1 hm.2)
    have h0 := hlm.hasDerivAt_eq_zero (hd m (Ioo_subset_Icc_self hm))
    have hinc : StrictMonoOn h (Icc m q) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc _ _) (hc.mono (Icc_subset_Icc hm.1.le le_rfl))
      intro u hu
      rw [interior_Icc] at hu
      rw [(hd u ⟨by linarith [hm.1, hu.1], hu.2.le⟩).deriv]
      exact hP m hm h0.ge u ⟨hu.1, hu.2.le⟩
    have h1 := hinc (left_mem_Icc.2 hm.2.le) (right_mem_Icc.2 hm.2.le) hm.2
    have h2 := hmx (right_mem_Icc.2 hpq)
    simp only [mem_ofPred_eq] at h2
    linarith
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨p, left_mem_Icc.2 hpq⟩ hc
  by_cases hmi : m ∈ Ioo p q
  · exact key m hmi hmax
  · apply key s hs
    intro u hu
    have hu' := hmax hu
    simp only [mem_ofPred_eq] at hu' ⊢
    have : h m ≤ max (h p) (h q) := by
      rcases eq_or_lt_of_le hm.1 with e | e
      · rw [← e]; exact le_max_left _ _
      rcases eq_or_lt_of_le hm.2 with e' | e'
      · rw [e']; exact le_max_right _ _
      exact absurd ⟨e, e'⟩ hmi
    linarith

/-- reflected version -/
lemma no_int_max' {h h' : ℝ → ℝ} {p q : ℝ} (hd : ∀ s ∈ Icc p q, HasDerivAt h (h' s) s)
    (hP : ∀ s1 ∈ Ioo p q, h' s1 ≤ 0 → ∀ s2 ∈ Ico p s1, h' s2 < 0) :
    ∀ s ∈ Ioo p q, h s < max (h p) (h q) := by
  intro s hs
  have hd' : ∀ u ∈ Icc (-q) (-p), HasDerivAt (fun u => h (-u)) (-h' (-u)) u := by
    intro u hu
    have := HasDerivAt.comp_const_sub (0 : ℝ) u (by rw [zero_sub]; exact hd (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩)
    simpa using this
  have := no_int_max hd' (fun s1 hs1 h1 s2 hs2 => by
    have := hP (-s1) ⟨by linarith [hs1.2], by linarith [hs1.1]⟩ (by linarith) (-s2)
      ⟨by linarith [hs2.2], by linarith [hs2.1]⟩
    linarith) (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
  simp only [neg_neg] at this
  rwa [max_comm] at this

end Fig8Cvx

-- ===== Cvx2 =====

/-! Planar convexity of a lobe: tangent lines are supporting lines; the convex hull. -/


namespace Fig8Cvx

open ComplexConjugate Set Complex Filter Topology

variable {x v a : ℝ → ℂ} {L : ℝ}

lemma cr_sub_right (p q w : ℂ) : cr p (q - w) = cr p q - cr p w := by simp only [cr_eq, sub_re, sub_im]; ring
lemma cr_add_right (p q w : ℂ) : cr p (q + w) = cr p q + cr p w := by simp only [cr_eq, add_re, add_im]; ring
lemma cr_neg_right (p q : ℂ) : cr p (-q) = -cr p q := by simp only [cr_eq, neg_re, neg_im]; ring
lemma cr_swap (p q : ℂ) : cr p q = -cr q p := by simp only [cr_eq]; ring
lemma cr_zero_right (p : ℂ) : cr p 0 = 0 := by simp [cr_eq]
lemma cr_ofReal_mul (p q : ℂ) (r : ℝ) : cr p ((r : ℂ) * q) = r * cr p q := by
  simp only [cr_eq, mul_re, mul_im, ofReal_re, ofReal_im]; ring
lemma cr_ofReal_mul_left (p q : ℂ) (r : ℝ) : cr ((r : ℂ) * p) q = r * cr p q := by
  simp only [cr_eq, mul_re, mul_im, ofReal_re, ofReal_im]; ring
lemma cr_I_self (p : ℂ) : cr p (I * p) = ‖p‖ ^ 2 := by
  rw [← normSq_eq_norm_sq, normSq_apply]; simp only [cr_eq, mul_re, mul_im, I_re, I_im]; ring

lemma continuous_cr (p : ℂ) : Continuous (cr p) := by
  have : cr p = fun w => p.re * w.im - p.im * w.re := by funext w; exact cr_eq p w
  rw [this]; fun_prop

lemma fwdP (H : LobeHyp x v a L) {t : ℝ} (ht : t ∈ Icc 0 L) :
    ∀ s1 ∈ Ioo t L, 0 ≤ cr (v t) (v s1) → ∀ s2 ∈ Ioc s1 L, 0 < cr (v t) (v s2) := by
  intro s1 hs1 h1 s2 hs2
  have hs1' : s1 ∈ Icc 0 L := ⟨by linarith [ht.1, hs1.1], hs1.2.le⟩
  have hs2' : s2 ∈ Icc 0 L := ⟨by linarith [ht.1, hs1.1, hs2.1], hs2.2⟩
  rw [cr_sin H hs1' ht] at h1
  rw [cr_sin H hs2' ht]
  have n1 : 0 < ‖v t‖ * ‖v s1‖ := mul_pos (norm_pos_iff.2 (v_ne H ht)) (norm_pos_iff.2 (v_ne H hs1'))
  have n2 : 0 < ‖v t‖ * ‖v s2‖ := mul_pos (norm_pos_iff.2 (v_ne H ht)) (norm_pos_iff.2 (v_ne H hs2'))
  have hsin1 : 0 ≤ Real.sin (φ v s1 - φ v t) := (mul_nonneg_iff_of_pos_left n1).1 h1
  have a1 : φ v s1 < φ v t := phi_anti H ht hs1' hs1.1
  have a2 : φ v s2 < φ v s1 := phi_anti H hs1' hs2' hs2.1
  have b1 := phi_lt_pi H ht
  have b2 := phi_gt (v := v) s2
  have hΔ1 : φ v s1 - φ v t ≤ -Real.pi := by
    by_contra hc
    push Not at hc
    have := Real.sin_neg_of_neg_of_neg_pi_lt (by linarith) hc
    linarith
  have : 0 < Real.sin (φ v s2 - φ v t) := by
    rw [← Real.sin_add_two_pi]
    apply Real.sin_pos_of_pos_of_lt_pi <;> linarith
  exact mul_pos n2 this

lemma bwdP (H : LobeHyp x v a L) {t : ℝ} (ht : t ∈ Icc 0 L) :
    ∀ s1 ∈ Ioo 0 t, cr (v t) (v s1) ≤ 0 → ∀ s2 ∈ Ico 0 s1, cr (v t) (v s2) < 0 := by
  intro s1 hs1 h1 s2 hs2
  have hs1' : s1 ∈ Icc 0 L := ⟨hs1.1.le, by linarith [ht.2, hs1.2]⟩
  have hs2' : s2 ∈ Icc 0 L := ⟨hs2.1, by linarith [ht.2, hs1.2, hs2.2]⟩
  rw [cr_sin H hs1' ht] at h1
  rw [cr_sin H hs2' ht]
  have n1 : 0 < ‖v t‖ * ‖v s1‖ := mul_pos (norm_pos_iff.2 (v_ne H ht)) (norm_pos_iff.2 (v_ne H hs1'))
  have n2 : 0 < ‖v t‖ * ‖v s2‖ := mul_pos (norm_pos_iff.2 (v_ne H ht)) (norm_pos_iff.2 (v_ne H hs2'))
  have hsin1 : Real.sin (φ v s1 - φ v t) ≤ 0 := by
    by_contra hc; push Not at hc
    have := mul_pos n1 hc; linarith
  have a1 : φ v t < φ v s1 := phi_anti H hs1' ht hs1.2
  have a2 : φ v s1 < φ v s2 := phi_anti H hs2' hs1' hs2.2
  have b1 := phi_lt_pi H hs2'
  have b2 := phi_gt (v := v) t
  have hΔ1 : Real.pi ≤ φ v s1 - φ v t := by
    by_contra hc
    push Not at hc
    have := Real.sin_pos_of_pos_of_lt_pi (by linarith) hc
    linarith
  have : Real.sin (φ v s2 - φ v t) < 0 := by
    rw [← Real.sin_sub_two_pi]
    apply Real.sin_neg_of_neg_of_neg_pi_lt <;> linarith
  exact mul_neg_of_pos_of_neg n2 this

lemma hfun_deriv (H : LobeHyp x v a L) (t : ℝ) :
    ∀ s ∈ Icc 0 L, HasDerivAt (fun s => cr (v t) (x s - x t)) (cr (v t) (v s)) s := fun s hs =>
  hasDerivAt_cr (v t) ((H.dx s hs).sub_const (x t))

lemma endv (H : LobeHyp x v a L) {t : ℝ} (ht : t ∈ Icc 0 L) : cr (v t) (0 - x t) ≤ 0 := by
  rw [zero_sub, cr_neg_right, cr_swap, neg_neg]
  rcases eq_or_lt_of_le ht.1 with e | e
  · rw [← e, H.x0, cr_eq]; simp
  rcases eq_or_lt_of_le ht.2 with e' | e'
  · rw [e', H.xL, cr_eq]; simp
  exact (H.ang t ⟨e, e'⟩).le

lemma claimA (H : LobeHyp x v a L) {t s : ℝ} (ht : t ∈ Icc 0 L) (hs : s ∈ Icc 0 L) :
    cr (v t) (x s - x t) ≤ 0 := by
  rcases lt_trichotomy s t with h | h | h
  · rcases eq_or_lt_of_le hs.1 with e | e
    · rw [← e, H.x0]; exact endv H ht
    have := no_int_max' (fun u hu => hfun_deriv H t u ⟨hu.1, hu.2.trans ht.2⟩) (bwdP H ht) s ⟨e, h⟩
    simp only [H.x0, sub_self, cr_zero_right] at this
    have h2 := endv H ht
    exact (this.trans_le (max_le h2 le_rfl)).le
  · rw [h, sub_self, cr_zero_right]
  · rcases eq_or_lt_of_le hs.2 with e | e
    · rw [e, H.xL]; exact endv H ht
    have := no_int_max (fun u hu => hfun_deriv H t u ⟨ht.1.trans hu.1, hu.2⟩) (fwdP H ht) s ⟨h, e⟩
    simp only [H.xL, sub_self, cr_zero_right] at this
    have h2 := endv H ht
    exact (this.trans_le (max_le le_rfl h2)).le

lemma strict0 (H : LobeHyp x v a L) {s : ℝ} (hs : s ∈ Ioo 0 L) : cr (v 0) (x s) < 0 := by
  have := no_int_max (fun u hu => hfun_deriv H 0 u ⟨hu.1, hu.2⟩) (fwdP H ⟨le_rfl, H.hL.le⟩) s hs
  simpa [H.xL, H.x0, cr_zero_right] using this

lemma strictL (H : LobeHyp x v a L) {s : ℝ} (hs : s ∈ Ioo 0 L) : cr (v L) (x s) < 0 := by
  have := no_int_max' (fun u hu => hfun_deriv H L u ⟨hu.1, hu.2⟩) (bwdP H ⟨H.hL.le, le_rfl⟩) s hs
  simpa [H.xL, H.x0, cr_zero_right] using this

/-! ### the convex hull -/

lemma convex_half (c p : ℂ) : Convex ℝ {w : ℂ | cr c (w - p) ≤ 0} := by
  have hlin : IsLinearMap ℝ (cr c) := by
    constructor
    · intro w1 w2; exact cr_add_right c w1 w2
    · intro r w; rw [Complex.real_smul, cr_ofReal_mul, smul_eq_mul]
  have e : {w : ℂ | cr c (w - p) ≤ 0} = {w : ℂ | cr c w ≤ cr c p} := by
    ext w; simp only [mem_setOf_eq, cr_sub_right, sub_nonpos]
  rw [e]; exact convex_halfSpace_le hlin _

lemma convex_S0 (c : ℂ) : Convex ℝ ({w : ℂ | cr c w < 0} ∪ {0}) := by
  intro w1 h1 w2 h2 α β hα hβ hab
  simp only [mem_union, mem_setOf_eq, mem_singleton_iff] at h1 h2 ⊢
  rw [Complex.real_smul, Complex.real_smul]
  rcases h1 with h1 | rfl <;> rcases h2 with h2 | rfl
  · left; rw [cr_add_right, cr_ofReal_mul, cr_ofReal_mul]
    rcases eq_or_lt_of_le hα with e | e
    · rw [← e] at hab ⊢; rw [zero_add] at hab; rw [hab]; linarith
    · nlinarith
  · rcases eq_or_lt_of_le hα with e | e
    · right; rw [← e]; simp
    · left; rw [mul_zero, add_zero, cr_ofReal_mul]; exact mul_neg_of_pos_of_neg e h1
  · rcases eq_or_lt_of_le hβ with e | e
    · right; rw [← e]; simp
    · left; rw [mul_zero, zero_add, cr_ofReal_mul]; exact mul_neg_of_pos_of_neg e h2
  · right; simp

variable (x L) in
/-- the convex set bounded by the lobe -/
noncomputable def Kl : Set ℂ := convexHull ℝ (x '' Icc 0 L)

lemma hull_sub_H (H : LobeHyp x v a L) {t : ℝ} (ht : t ∈ Icc 0 L) :
    Kl x L ⊆ {w | cr (v t) (w - x t) ≤ 0} := by
  apply convexHull_min _ (convex_half _ _)
  rintro _ ⟨s, hs, rfl⟩
  exact claimA H ht hs

lemma hull_sub_S0 (H : LobeHyp x v a L) {t : ℝ} (ht : t = 0 ∨ t = L) :
    Kl x L ⊆ {w | cr (v t) w < 0} ∪ {0} := by
  apply convexHull_min _ (convex_S0 _)
  rintro _ ⟨s, hs, rfl⟩
  rcases eq_or_lt_of_le hs.1 with e | e
  · right; rw [← e, H.x0]; rfl
  rcases eq_or_lt_of_le hs.2 with e' | e'
  · right; rw [e', H.xL]; rfl
  left
  rcases ht with rfl | rfl
  · exact strict0 H ⟨e, e'⟩
  · exact strictL H ⟨e, e'⟩

lemma hull_props (H : LobeHyp x v a L) {w : ℂ} (hw : w ∈ Kl x L) (hne : w ≠ 0) :
    cr (v 0) w < 0 ∧ cr (v L) w < 0 ∧ 0 < w.re := by
  have h0 := hull_sub_S0 H (Or.inl rfl) hw
  have hL := hull_sub_S0 H (Or.inr rfl) hw
  simp only [mem_union, mem_setOf_eq, mem_singleton_iff] at h0 hL
  have a0 := h0.resolve_right hne
  have aL := hL.resolve_right hne
  refine ⟨a0, aL, ?_⟩
  rw [H.vL, cr_eq] at aL
  rw [cr_eq] at a0
  simp only [neg_re, conj_re, neg_im, conj_im, neg_neg] at aL
  have := H.v0im
  nlinarith

end Fig8Cvx

-- ===== Cvx3 =====

/-! Planar convexity of a lobe: rays, interior, frontier. -/


namespace Fig8Cvx

open ComplexConjugate Set Complex Filter Topology

variable {x v a : ℝ → ℂ} {L : ℝ}

lemma contOn_x (H : LobeHyp x v a L) : ContinuousOn x (Icc 0 L) := fun s hs =>
  (H.dx s hs).continuousAt.continuousWithinAt

lemma polar (H : LobeHyp x v a L) {s1 s2 : ℝ} (h1 : s1 ∈ Ioo 0 L) (h2 : s2 ∈ Ioo 0 L) (h : s1 < s2) :
    cr (x s1) (x s2) < 0 := by
  set σ : ℝ → ℝ := fun t => (x t).im / (x t).re
  have hσ : ∀ t ∈ Ioo 0 L, HasDerivAt σ (((v t).im * (x t).re - (x t).im * (v t).re) / (x t).re ^ 2) t := by
    intro t ht
    exact (hasDerivAt_im' (H.dx t (Ioo_subset_Icc_self ht))).div
      (hasDerivAt_re' (H.dx t (Ioo_subset_Icc_self ht))) (H.re t ht).ne'
  have hanti : StrictAntiOn σ (Ioo 0 L) := by
    apply strictAntiOn_of_deriv_neg (convex_Ioo 0 L)
    · exact fun t ht => (hσ t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      rw [(hσ t ht).deriv]
      have := H.ang t ht
      rw [cr_eq] at this
      apply div_neg_of_neg_of_pos _ (by have := H.re t ht; positivity)
      linarith
  have hlt := hanti h1 h2 h
  have r1 := H.re s1 h1
  have r2 := H.re s2 h2
  simp only [σ] at hlt
  rw [div_lt_div_iff₀ r2 r1] at hlt
  rw [cr_eq]
  linarith

/-- every nonzero point of the hull lies on a ray through a lobe point, inside it -/
lemma ray (H : LobeHyp x v a L) {w : ℂ} (hw : w ∈ Kl x L) (hne : w ≠ 0) :
    ∃ t ∈ Ioo 0 L, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧ w = (r : ℂ) * x t := by
  obtain ⟨a0, aL, hre⟩ := hull_props H hw hne
  have hL := H.hL
  set g : ℝ → ℝ := fun s => cr (x s) w
  have hg : ∀ s ∈ Icc 0 L, HasDerivAt g (cr (v s) w) s := fun s hs => hasDerivAt_cr' w (H.dx s hs)
  have hgc : ContinuousOn g (Icc 0 L) := fun s hs => (hg s hs).continuousAt.continuousWithinAt
  have hvc : ∀ s ∈ Icc 0 L, ContinuousAt (fun s => cr (v s) w) s := fun s hs => by
    have : (fun s => cr (v s) w) = fun s => (v s).re * w.im - (v s).im * w.re := by
      funext s; exact cr_eq _ _
    rw [this]
    have hv := (H.dv s hs).continuousAt
    exact ((Complex.continuous_re.continuousAt.comp hv).mul continuousAt_const).sub
      ((Complex.continuous_im.continuousAt.comp hv).mul continuousAt_const)
  -- near 0
  obtain ⟨ε, hε, hε'⟩ := Metric.eventually_nhds_iff.1
    ((hvc 0 ⟨le_rfl, hL.le⟩).eventually (gt_mem_nhds a0))
  obtain ⟨ε', hε2, hε2'⟩ := Metric.eventually_nhds_iff.1
    ((hvc L ⟨hL.le, le_rfl⟩).eventually (gt_mem_nhds aL))
  set s1 := min (ε / 2) (L / 2)
  set s2 := max (L - ε' / 2) (L / 2)
  have hs1 : 0 < s1 := lt_min (by linarith) (by linarith)
  have hs1L : s1 ≤ L / 2 := min_le_right _ _
  have hs2L : L / 2 ≤ s2 := le_max_right _ _
  have hs2 : s2 < L := max_lt (by linarith) (by linarith)
  have g0 : g 0 = 0 := by simp [g, H.x0, cr_eq]
  have gL : g L = 0 := by simp [g, H.xL, cr_eq]
  have hneg1 : g s1 < 0 := by
    have : StrictAntiOn g (Icc 0 s1) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hgc.mono (Icc_subset_Icc le_rfl (by linarith)))
      intro u hu
      rw [interior_Icc] at hu
      rw [(hg u ⟨hu.1.le, by linarith [hu.2]⟩).deriv]
      apply hε'
      rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
      linarith [hu.2, min_le_left (ε / 2) (L / 2)]
    have := this (left_mem_Icc.2 hs1.le) (right_mem_Icc.2 hs1.le) hs1
    linarith
  have hpos2 : 0 < g s2 := by
    have : StrictAntiOn g (Icc s2 L) := by
      apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (hgc.mono (Icc_subset_Icc (by linarith) le_rfl))
      intro u hu
      rw [interior_Icc] at hu
      rw [(hg u ⟨by linarith [hu.1], hu.2.le⟩).deriv]
      apply hε2'
      rw [Real.dist_eq, abs_of_neg (by linarith [hu.2])]
      linarith [hu.1, le_max_left (L - ε' / 2) (L / 2)]
    have := this (left_mem_Icc.2 hs2.le) (right_mem_Icc.2 hs2.le) hs2
    linarith
  obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (by linarith : s1 ≤ s2)
    (hgc.mono (Icc_subset_Icc hs1.le hs2.le)) ⟨hneg1.le, hpos2.le⟩
  have ht' : t ∈ Ioo 0 L := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hxr := H.re t ht'
  refine ⟨t, ht', w.re / (x t).re, div_pos hre hxr, ?_, ?_⟩
  · -- r ≤ 1 from the supporting line at t
    have hH := hull_sub_H H (Ioo_subset_Icc_self ht') hw
    simp only [mem_setOf_eq] at hH
    have hw' : w = ((w.re / (x t).re : ℝ) : ℂ) * x t := by
      apply Complex.ext
      · simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; field_simp
      · simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
        have : g t = 0 := hgt
        simp only [g, cr_eq] at this
        field_simp
        linarith
    rw [hw', show ((w.re / (x t).re : ℝ) : ℂ) * x t - x t = (((w.re / (x t).re) - 1 : ℝ) : ℂ) * x t by
      push_cast; ring, cr_ofReal_mul] at hH
    have hc : 0 < cr (v t) (x t) := by rw [cr_swap]; linarith [H.ang t ht']
    by_contra hc'
    push Not at hc'
    have := mul_pos (by linarith : (0 : ℝ) < w.re / (x t).re - 1) hc
    linarith
  · apply Complex.ext
    · simp only [mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]; field_simp
    · simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
      have : g t = 0 := hgt
      simp only [g, cr_eq] at this
      field_simp
      linarith

lemma combo_mem {K : Set ℂ} (hK : Convex ℝ K) (h0 : (0 : ℂ) ∈ K) {X B : ℂ} (hX : X ∈ K) (hB : B ∈ K)
    {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β) (h1 : α + β ≤ 1) : (α : ℂ) * X + (β : ℂ) * B ∈ K := by
  rcases eq_or_lt_of_le (add_nonneg hα hβ) with e | e
  · have ha : α = 0 := by linarith
    have hb : β = 0 := by linarith
    simp [ha, hb, h0]
  have hP := hK hX hB (div_nonneg hα e.le) (div_nonneg hβ e.le) (by field_simp)
  have hQ := hK hP h0 e.le (by linarith : (0 : ℝ) ≤ 1 - (α + β)) (by ring)
  convert hQ using 1
  simp only [Complex.real_smul, smul_zero, add_zero]
  push_cast
  have hne : (α : ℂ) + β ≠ 0 := by exact_mod_cast e.ne'
  field_simp

lemma mem_hull (H : LobeHyp x v a L) {s : ℝ} (hs : s ∈ Icc 0 L) : x s ∈ Kl x L :=
  subset_convexHull ℝ _ ⟨s, hs, rfl⟩

lemma zero_mem_hull (H : LobeHyp x v a L) : (0 : ℂ) ∈ Kl x L := by
  have := mem_hull H ⟨le_rfl, H.hL.le⟩; rwa [H.x0] at this

/-- points strictly inside a ray are interior -/
lemma interior_ray (H : LobeHyp x v a L) {t r : ℝ} (ht : t ∈ Ioo 0 L) (hr0 : 0 < r) (hr1 : r < 1) :
    (r : ℂ) * x t ∈ interior (Kl x L) := by
  have hK : Convex ℝ (Kl x L) := convex_convexHull ℝ _
  have h0 := zero_mem_hull H
  set X := x t
  set B := x ((t + L) / 2)
  set C := x (t / 2)
  have hXK : X ∈ Kl x L := mem_hull H (Ioo_subset_Icc_self ht)
  have hBK : B ∈ Kl x L := mem_hull H ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have hCK : C ∈ Kl x L := mem_hull H ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩
  have cB : cr X B < 0 := polar H ht ⟨by linarith [ht.1, ht.2], by linarith [ht.1, ht.2]⟩ (by linarith [ht.1, ht.2])
  have cC : 0 < cr X C := by
    have hC' : t / 2 ∈ Ioo 0 L := ⟨by linarith [ht.1], by linarith [ht.1, ht.2]⟩
    have := polar H hC' ht (by linarith [ht.1])
    rw [cr_swap]; linarith
  -- coordinates
  have decomp : ∀ (Y w : ℂ), cr X Y ≠ 0 →
      w = ((-cr Y w / cr X Y : ℝ) : ℂ) * X + ((cr X w / cr X Y : ℝ) : ℂ) * Y := by
    intro Y w hY
    rw [cr_eq] at hY
    have hinv : (X.re * Y.im - X.im * Y.re) * (X.re * Y.im - X.im * Y.re)⁻¹ = 1 := mul_inv_cancel₀ hY
    apply Complex.ext
    · simp only [add_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, cr_eq, div_eq_mul_inv]
      linear_combination (-w.re) * hinv
    · simp only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero, cr_eq, div_eq_mul_inv]
      linear_combination (-w.im) * hinv
  set w0 := (r : ℂ) * X
  have hcont : ∀ Y : ℂ, Continuous fun w => (-cr Y w / cr X Y) := fun Y =>
    ((continuous_cr Y).neg).div_const _
  have hcont2 : ∀ Y : ℂ, Continuous fun w => (-cr Y w / cr X Y) + cr X w / cr X Y := fun Y =>
    (hcont Y).add ((continuous_cr X).div_const _)
  have val1 : ∀ Y : ℂ, cr X Y ≠ 0 → -cr Y w0 / cr X Y = r := by
    intro Y hY
    show -cr Y ((r : ℂ) * X) / cr X Y = r
    rw [cr_ofReal_mul, cr_swap Y X]; field_simp
  have val2 : ∀ Y : ℂ, cr X Y ≠ 0 → -cr Y w0 / cr X Y + cr X w0 / cr X Y = r := by
    intro Y hY
    rw [val1 Y hY]
    show r + cr X ((r : ℂ) * X) / cr X Y = r
    have : cr X X = 0 := by rw [cr_eq]; ring
    rw [cr_ofReal_mul, this]; simp
  have e1 : ∀ Y : ℂ, cr X Y ≠ 0 → ∀ᶠ w in 𝓝 w0, 0 < -cr Y w / cr X Y := fun Y hY =>
    (hcont Y).continuousAt.eventually (lt_mem_nhds (by show (0 : ℝ) < -cr Y w0 / cr X Y; rw [val1 Y hY]; exact hr0))
  have e2 : ∀ Y : ℂ, cr X Y ≠ 0 → ∀ᶠ w in 𝓝 w0, -cr Y w / cr X Y + cr X w / cr X Y < 1 :=
    fun Y hY => (hcont2 Y).continuousAt.eventually (gt_mem_nhds (by show -cr Y w0 / cr X Y + cr X w0 / cr X Y < 1; rw [val2 Y hY]; exact hr1))
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [e1 B cB.ne, e2 B cB.ne, e1 C cC.ne', e2 C cC.ne'] with w hb1 hb2 hc1 hc2
  rcases le_total (cr X w) 0 with hs | hs
  · rw [decomp B w cB.ne]
    exact combo_mem hK h0 hXK hBK hb1.le (div_nonneg_of_nonpos hs cB.le) hb2.le
  · rw [decomp C w cC.ne']
    exact combo_mem hK h0 hXK hCK hc1.le (div_nonneg hs cC.le) hc2.le

lemma hull_closed (H : LobeHyp x v a L) : IsClosed (Kl x L) := by
  have hstar : Kl x L = (fun p : ℝ × ℝ => (p.1 : ℂ) * x p.2) '' (Icc 0 1 ×ˢ Icc 0 L) := by
    ext w
    constructor
    · intro hw
      by_cases hne : w = 0
      · exact ⟨(0, 0), ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, H.hL.le⟩⟩, by simp only [ofReal_zero, zero_mul]; exact hne.symm⟩
      obtain ⟨t, ht, r, hr0, hr1, rfl⟩ := ray H hw hne
      exact ⟨(r, t), ⟨⟨hr0.le, hr1⟩, Ioo_subset_Icc_self ht⟩, rfl⟩
    · rintro ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩
      have := combo_mem (convex_convexHull ℝ _) (zero_mem_hull H) (mem_hull H ht) (mem_hull H ht)
        hr.1 le_rfl (by linarith [hr.2])
      simp only [ofReal_zero, zero_mul, add_zero] at this
      exact this
  rw [hstar]
  apply (IsCompact.image_of_continuousOn (isCompact_Icc.prod isCompact_Icc) _).isClosed
  intro p hp
  apply ContinuousAt.continuousWithinAt
  apply ContinuousAt.mul (Complex.continuous_ofReal.continuousAt.comp continuous_fst.continuousAt)
  exact ((H.dx p.2 hp.2).continuousAt).comp continuous_snd.continuousAt

lemma not_interior (H : LobeHyp x v a L) {t : ℝ} (ht : t ∈ Icc 0 L) : x t ∉ interior (Kl x L) := by
  intro hint
  rw [mem_interior_iff_mem_nhds] at hint
  have hc : Continuous fun ε : ℝ => x t + (ε : ℂ) * (I * v t) := by fun_prop
  have h0 : (fun ε : ℝ => x t + (ε : ℂ) * (I * v t)) 0 = x t := by simp
  have := hc.continuousAt.preimage_mem_nhds (h0 ▸ hint)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 this
  have hm : δ / 2 ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (by linarith)]; linarith
  have hK := hull_sub_H H ht (hball hm)
  simp only [mem_setOf_eq, add_sub_cancel_left, cr_ofReal_mul, cr_I_self] at hK
  have := norm_pos_iff.2 (v_ne H ht)
  have : 0 < δ / 2 * ‖v t‖ ^ 2 := by positivity
  linarith

/-- **Abstract lobe theorem.** -/
theorem lobe_convex (H : LobeHyp x v a L) :
    ∃ K : Set ℂ, Convex ℝ K ∧ (interior K).Nonempty ∧ frontier K = x '' Icc 0 L := by
  refine ⟨Kl x L, convex_convexHull ℝ _, ⟨_, interior_ray H (t := L / 2) ⟨by linarith [H.hL],
    by linarith [H.hL]⟩ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)⟩, ?_⟩
  rw [frontier, (hull_closed H).closure_eq]
  ext w
  constructor
  · rintro ⟨hw, hni⟩
    by_cases hne : w = 0
    · exact ⟨0, ⟨le_rfl, H.hL.le⟩, by rw [H.x0, hne]⟩
    obtain ⟨t, ht, r, hr0, hr1, rfl⟩ := ray H hw hne
    rcases eq_or_lt_of_le hr1 with e | e
    · exact ⟨t, Ioo_subset_Icc_self ht, by rw [e]; simp⟩
    · exact absurd (interior_ray H ht hr0 e) hni
  · rintro ⟨t, ht, rfl⟩
    exact ⟨mem_hull H ht, not_interior H ht⟩

end Fig8Cvx

-- ===== Cvx4 =====

/-! Convex lobes for a figure-eight built from arc data: transport of curvature to the lobe. -/

open ComplexConjugate Set Filter Topology Fig8Cvx

namespace Figure8

variable {τ ε : ℝ} {y : ℝ → Fin 3 → ℂ}

abbrev St3 := (Fin 3 → ℂ) × (Fin 3 → ℂ)

/-- curvature (cross product of velocity and acceleration) of body `i` -/
noncomputable def κ (P : St3) (i : Fin 3) : ℝ := cr (P.2 i) (accel P.1 i)

/-- shift by `2τ` -/
noncomputable def TA (P : St3) : St3 :=
  (fun k => -conj (P.1 (rot.symm k)), fun k => -conj (P.2 (rot.symm k)))
/-- reflection about `τ` -/
noncomputable def TR (P : St3) : St3 :=
  (fun k => conj (P.1 (sw01 k)), fun k => -conj (P.2 (sw01 k)))

lemma accel_c (q : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    accel (fun k => conj (q (σ k))) i = conj (accel q (σ i)) := by
  rw [accel_eq_sum, accel_eq_sum]
  have : ∀ j, (conj (q (σ j)) - conj (q (σ i))) / ((‖conj (q (σ j)) - conj (q (σ i))‖ ^ 3 : ℝ) : ℂ) =
      conj ((q (σ j) - q (σ i)) / ((‖q (σ j) - q (σ i)‖ ^ 3 : ℝ) : ℂ)) := by
    intro j; rw [← map_sub, Complex.norm_conj, map_div₀, Complex.conj_ofReal]
  simp_rw [this, ← map_sum]
  congr 1
  exact Equiv.sum_comp σ (fun j => (q j - q (σ i)) / ((‖q j - q (σ i)‖ ^ 3 : ℝ) : ℂ))

lemma accel_nc (q : Fin 3 → ℂ) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    accel (fun k => -conj (q (σ k))) i = -conj (accel q (σ i)) := by
  rw [accel_eq_sum, accel_eq_sum]
  have : ∀ j, (-conj (q (σ j)) - -conj (q (σ i))) / ((‖-conj (q (σ j)) - -conj (q (σ i))‖ ^ 3 : ℝ) : ℂ) =
      -conj ((q (σ j) - q (σ i)) / ((‖q (σ j) - q (σ i)‖ ^ 3 : ℝ) : ℂ)) := by
    intro j
    rw [show -conj (q (σ j)) - -conj (q (σ i)) = -conj (q (σ j) - q (σ i)) by rw [map_sub]; ring,
      norm_neg, Complex.norm_conj, neg_div, map_div₀, Complex.conj_ofReal]
  simp_rw [this, Finset.sum_neg_distrib, ← map_sum]
  congr 2
  exact Equiv.sum_comp σ (fun j => (q j - q (σ i)) / ((‖q j - q (σ i)‖ ^ 3 : ℝ) : ℂ))

lemma κ_TA (P : St3) (i : Fin 3) : κ (TA P) i = -κ P (rot.symm i) := by
  unfold κ TA
  simp only
  rw [accel_nc]
  simp only [cr_eq, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
  ring

lemma κ_TR (P : St3) (i : Fin 3) : κ (TR P) i = κ P (sw01 i) := by
  unfold κ TR
  simp only
  rw [accel_c]
  simp only [cr_eq, Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
  ring

lemma slit_nc (w : ℂ) : Complex.I * -conj w ∈ Complex.slitPlane ↔ Complex.I * w ∈ Complex.slitPlane := by
  simp only [Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.neg_re, Complex.neg_im, Complex.conj_re, Complex.conj_im]
  constructor <;> rintro (h | h) <;> [left; right; left; right] <;> simpa using h

/-- curvature and tangent-direction data on the arc -/
structure CurvData (τ : ℝ) (y : ℝ → Fin 3 → ℂ) : Prop where
  c0 : ∀ s ∈ Ioc 0 τ, κ (lift y s) 0 < 0
  c1 : ∀ s ∈ Icc 0 τ, κ (lift y s) 1 < 0
  c2 : ∀ s ∈ Icc 0 τ, 0 < κ (lift y s) 2
  d0 : ∀ s ∈ Icc 0 τ, 0 < ((lift y s).2 0).re
  d1 : ∀ s ∈ Icc 0 τ, ((lift y s).2 1).re < 0
  d2 : ∀ s ∈ Icc 0 τ, ((lift y s).2 2).im < 0

lemma slit_of {w : ℂ} (h : w.re ≠ 0 ∨ w.im < 0) : Complex.I * w ∈ Complex.slitPlane := by
  simp only [Complex.mem_slitPlane_iff, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  rcases h with h | h
  · right; simpa using h
  · left; simp; linarith

lemma lobe_curv_slit (h : ArcData τ ε y) (hc : CurvData τ y) {t : ℝ} (ht : t ∈ Icc 0 (6 * τ)) :
    (t ∈ Ioo 0 (6 * τ) → κ (lift (Qf τ y) t) 0 < 0) ∧
      Complex.I * (lift (Qf τ y) t).2 0 ∈ Complex.slitPlane := by
  have hτ := h.tau_pos
  have hy := lift_Q_y h
  have hr : ∀ s ∈ Icc 0 τ, lift (Qf τ y) (2 * τ - s) = TR (lift y s) := lift_Q_refl h
  have hadd : ∀ t, lift (Qf τ y) (t + 2 * τ) = TA (lift (Qf τ y) t) := lift_Q_add h
  have vTA : ∀ P : St3, (TA P).2 0 = -conj (P.2 2) := fun P => rfl
  have vTR : ∀ P : St3, (TR P).2 0 = -conj (P.2 1) := fun P => rfl
  have vTA2 : ∀ P : St3, (TA P).2 2 = -conj (P.2 1) := fun P => rfl
  have vTA1 : ∀ P : St3, (TA P).2 1 = -conj (P.2 0) := fun P => rfl
  have vTR2 : ∀ P : St3, (TR P).2 2 = -conj (P.2 2) := fun P => rfl
  have vTR1 : ∀ P : St3, (TR P).2 1 = -conj (P.2 0) := fun P => rfl
  rcases le_or_gt t τ with h1 | h1
  · rw [hy t ⟨ht.1, h1⟩]
    exact ⟨fun ht' => hc.c0 t ⟨ht'.1, h1⟩, slit_of (Or.inl (hc.d0 t ⟨ht.1, h1⟩).ne')⟩
  rcases le_or_gt t (2 * τ) with h2 | h2
  · have hs : 2 * τ - t ∈ Icc 0 τ := ⟨by linarith, by linarith⟩
    have e := hr _ hs
    rw [show 2 * τ - (2 * τ - t) = t by ring] at e
    rw [e, κ_TR, vTR, slit_nc]
    exact ⟨fun _ => hc.c1 _ hs, slit_of (Or.inl (hc.d1 _ hs).ne)⟩
  rcases le_or_gt t (3 * τ) with h3 | h3
  · have hs : t - 2 * τ ∈ Icc 0 τ := ⟨by linarith, by linarith⟩
    have e := hadd (t - 2 * τ)
    rw [sub_add_cancel] at e
    rw [e, hy _ hs, κ_TA, vTA, slit_nc]
    exact ⟨fun _ => by simp only [rots_0]; linarith [hc.c2 _ hs], slit_of (Or.inr (hc.d2 _ hs))⟩
  rcases le_or_gt t (4 * τ) with h4 | h4
  · have hs : 4 * τ - t ∈ Icc 0 τ := ⟨by linarith, by linarith⟩
    have e := hadd (2 * τ - (4 * τ - t))
    rw [show 2 * τ - (4 * τ - t) + 2 * τ = t by ring] at e
    rw [e, hr _ hs, κ_TA, κ_TR, vTA, vTR2, slit_nc, slit_nc]
    exact ⟨fun _ => by simp only [rots_0, sw01_2]; linarith [hc.c2 _ hs], slit_of (Or.inr (hc.d2 _ hs))⟩
  rcases le_or_gt t (5 * τ) with h5 | h5
  · have hs : t - 4 * τ ∈ Icc 0 τ := ⟨by linarith, by linarith⟩
    have e := hadd (t - 4 * τ + 2 * τ)
    rw [show t - 4 * τ + 2 * τ + 2 * τ = t by ring, hadd (t - 4 * τ), hy _ hs] at e
    rw [e, κ_TA, κ_TA, vTA, vTA2, slit_nc, slit_nc]
    exact ⟨fun _ => by simp only [rots_0, rots_2, neg_neg]; exact hc.c1 _ hs,
      slit_of (Or.inl (hc.d1 _ hs).ne)⟩
  · have hs' : 6 * τ - t ∈ Icc 0 τ := ⟨by linarith [ht.2], by linarith⟩
    have e := hadd (2 * τ - (6 * τ - t) + 2 * τ)
    rw [show 2 * τ - (6 * τ - t) + 2 * τ + 2 * τ = t by ring, hadd (2 * τ - (6 * τ - t)),
      hr _ hs'] at e
    rw [e, κ_TA, κ_TA, κ_TR, vTA, vTA2, vTR1, slit_nc, slit_nc, slit_nc]
    refine ⟨fun ht' => ?_, slit_of (Or.inl (hc.d0 _ hs').ne')⟩
    simp only [rots_0, rots_2, sw01_1, neg_neg]
    exact hc.c0 _ ⟨by linarith [ht'.2], by linarith⟩

/-- **Convex lobes from arc data.** -/
theorem convex_of_arc (h : ArcData τ ε y) (hl : LobeData τ y) (hc : CurvData τ y)
    (hv0 : 0 < ((lift y 0).2 0).re ∧ 0 < ((lift y 0).2 0).im) :
    ∃ K : Set ℂ, Convex ℝ K ∧ (interior K).Nonempty ∧
      frontier K = (fun t => Qf τ y t 0) '' Icc 0 (12 * τ / 2) := by
  have hτ := h.tau_pos
  have hF := figure_eight_of_arc h hl
  set x : ℝ → ℂ := fun t => Qf τ y t 0
  have hd : ∀ t, HasDerivAt x ((lift (Qf τ y) t).2 0) t := fun t =>
    (((Q_sol h t).2.1 0).differentiableAt (by norm_num)).hasDerivAt
  have hdv : ∀ t, HasDerivAt (fun t => (lift (Qf τ y) t).2 0) (accel (lift (Qf τ y) t).1 0) t := by
    intro t
    have := hasDerivAt_lift (Q_sol h t)
    exact hasDerivAt_pi.mp this.snd 0
  have h6 : 12 * τ / 2 = 6 * τ := by ring
  rw [h6]
  have v0 : (lift (Qf τ y) 0).2 0 = (lift y 0).2 0 := by rw [lift_Q_y h 0 ⟨le_rfl, hτ.le⟩]
  apply lobe_convex (v := fun t => (lift (Qf τ y) t).2 0) (a := fun t => accel (lift (Qf τ y) t).1 0)
  refine ⟨by positivity, fun s _ => hd s, fun s _ => hdv s, hF.apply_zero, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have := hF.apply_half; rwa [h6] at this
  · intro s hs; exact (lobe_point h hl hs).1
  · intro s hs; rw [cr_eq]; have := (lobe_point h hl hs).2
    simp only [Complex.mul_im, Complex.conj_re, Complex.conj_im] at this
    have e : (lift (Qf τ y) s).1 0 = Qf τ y s 0 := rfl
    rw [e] at this
    simp only [x]; linarith
  · intro s hs; exact (lobe_curv_slit h hc hs).2
  · intro s hs; exact (lobe_curv_slit h hc (Ioo_subset_Icc_self hs)).1 hs
  · rw [v0]; exact hv0.1
  · rw [v0]; exact hv0.2
  · -- velocity at the half period
    have e : ∀ t, x (t + 6 * τ) = -conj (x t) := fun t => Q_add6 h t
    have d1 : HasDerivAt (fun t => x (t + 6 * τ)) ((lift (Qf τ y) (0 + 6 * τ)).2 0) 0 :=
      (hd (0 + 6 * τ)).comp_add_const 0 (6 * τ)
    have d2 : HasDerivAt (fun t => -conj (x t)) (-conj ((lift (Qf τ y) 0).2 0)) 0 :=
      (hd 0).star.neg
    have : (fun t => x (t + 6 * τ)) = fun t => -conj (x t) := funext e
    rw [this] at d1
    have := d1.unique d2
    simp only [zero_add] at this
    exact this

end Figure8

-- ===== Main7 =====

open ComplexConjugate Set Figure8 Metric Fig8Cvx

namespace Fig8C

def CC (k : ℕ) : St → Bool := if k < 2 then chkCurvBase else chkCurvFar

/-- the kernel-checked curvature certificate (reusing the chunk boxes) -/
structure CCert : Prop where
  chunks : ∀ k < 10, run hd (CC k) 40 (XS k) = some (XS (k + 1))

theorem curv_chain (hc : Cert) (hcc : CCert) {z : Fin 4 → ℝ} (hz : z ∈ closedBall zc rr) :
    ∀ j < 10, ∀ s ∈ Icc (tk j) (tk (j + 1)), ∃ B, CC j B = true ∧ okSt B = true ∧ St.mem (αz z s) B := by
  intro j hj s hs
  have hx := (box_chain hc hz j hj.le).1
  have := (run_sound (αzD z) hh_pos hdOK 40 (tk_dom hj) (hcc.chunks j hj) hx).2 (by norm_num)
  rw [tk_succ] at this
  exact this s hs

lemma CC_base {j : ℕ} {B : St} (h : CC j B = true) : chkCurvBase B = true := by
  unfold CC at h; split_ifs at h
  · exact h
  · unfold chkCurvFar at h; simp only [Bool.and_eq_true] at h; exact h.1

lemma cr_mem {p q : ℂ} {P Q : P2} (hp : P2.mem p P) (hq : P2.mem q Q) : IV.mem (cr p q) (imcI P Q) := by
  rw [cr_eq]; exact IV.sub_mem (IV.mul_mem hp.1 hq.2) (IV.mul_mem hp.2 hq.1)

lemma hasDerivAt_cr2 {f g : ℝ → ℂ} {f' g' : ℂ} {s : ℝ} (hf : HasDerivAt f f' s) (hg : HasDerivAt g g' s) :
    HasDerivAt (fun u => cr (f u) (g u)) (cr f' (g s) + cr (f s) g') s := by
  have := (((hasDerivAt_re' hf).mul (hasDerivAt_im' hg)).sub ((hasDerivAt_im' hf).mul (hasDerivAt_re' hg)))
  refine (this.congr_deriv (by rw [cr_eq, cr_eq]; ring)).congr_of_eventuallyEq ?_
  filter_upwards with u
  simp only [Pi.sub_apply, Pi.mul_apply, cr_eq]

lemma lift_yz {z : Fin 4 → ℝ} {s : ℝ} (hs : s ∈ Icc 0 τ0) :
    lift (yz z) s = ((αz z s).1, (αz z s).2) := by
  unfold lift
  congr 1
  funext i
  exact deriv_yz (Icc_dom hs) i

theorem curvData (hc : Cert) (hcc : CCert) {z : Fin 4 → ℝ} (hz : z ∈ closedBall zc rr) :
    CurvData τ0 (yz z) := by
  have hall : ∀ s ∈ Icc 0 τ0, ∃ B, chkCurvBase B = true ∧ okSt B = true ∧ St.mem (αz z s) B := by
    intro s hs
    obtain ⟨j, hj, hsj⟩ := cover hs
    obtain ⟨B, h1, h2, h3⟩ := curv_chain hc hcc hz j hj s hsj
    exact ⟨B, CC_base h1, h2, h3⟩
  have kap : ∀ s ∈ Icc 0 τ0, ∀ i, κ (lift (yz z) s) i = cr ((αz z s).2 i) (accel (αz z s).1 i) := by
    intro s hs i; rw [lift_yz hs]; rfl
  have vel : ∀ s ∈ Icc 0 τ0, ∀ i, (lift (yz z) s).2 i = (αz z s).2 i := by
    intro s hs i; rw [lift_yz hs]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s hs
    have hs' : s ∈ Icc 0 τ0 := ⟨hs.1.le, hs.2⟩
    rw [kap s hs']
    by_cases h2 : s ≤ tk 2
    · -- near the crossing: κ₀(0) = 0 and κ₀' = cr(v₀, j₀) < 0
      have hT : ∀ u ∈ Icc 0 s, u ∈ Icc 0 τ0 := fun u hu => ⟨hu.1, hu.2.trans hs.2⟩
      have hT2 : ∀ u ∈ Icc 0 s, u ∈ Icc 0 (tk 2) := fun u hu => ⟨hu.1, hu.2.trans h2⟩
      have hd : ∀ u ∈ Icc 0 s, HasDerivAt (fun u => cr ((αz z u).2 0) (accel (αz z u).1 0))
          (cr (accel (αz z u).1 0) (accel (αz z u).1 0) + cr ((αz z u).2 0) (jerk (αz z u).1 (αz z u).2 0)) u := by
        intro u hu
        obtain ⟨B, -, hok, hm⟩ := near_box hc hz (hT2 u hu)
        have hv := dvel (αzD z) (Icc_dom (hT u hu)) 0
        rw [accelR_eq (okSt_Sep hm hok) (by norm_num)] at hv
        have ha := hasDerivAt_accel (γ := fun w => (αz z w).1) (dposv (αzD z) (Icc_dom (hT u hu)))
          (ne_of_box hm hok) 0
        exact hasDerivAt_cr2 hv ha
      obtain ⟨c, hc', e⟩ := mvt_Icc hs.1 hd
      have k0 : cr ((αz z 0).2 0) (accel (αz z 0).1 0) = 0 := by
        rw [αz0, accel_Xs, cr_zero_right]
      rw [k0, sub_zero] at e
      rw [e]
      have hcc' : c ∈ Icc 0 (tk 2) := hT2 c (Ioo_subset_Icc_self hc')
      obtain ⟨B, hn, hok, hm⟩ := near_box hc hz hcc'
      unfold chkNear at hn; simp only [Bool.and_eq_true] at hn
      have hv := P2.mem_sub' hn.1.2 hm.2.2.2.1
      have hj := P2.mem_sub' hn.2 (jrk_mem hm hok).1
      have hm2 := cr_mem hv hj
      have h0 := toR_lt VJ_neg
      rw [toR_zero] at h0
      have hself : cr (accel (αz z c).1 0) (accel (αz z c).1 0) = 0 := by rw [cr_eq]; ring
      rw [hself, zero_add]
      exact mul_neg_of_pos_of_neg (by linarith [hc'.1, hc'.2]) (lt_of_le_of_lt hm2.2 h0)
    · -- far: the box check for body 0
      push Not at h2
      obtain ⟨j, hj, hsj⟩ := cover hs'
      obtain ⟨B, h1, hok, hm⟩ := curv_chain hc hcc hz j hj s hsj
      have hj2 : ¬ j < 2 := fun h => by
        have := tk_mono (show j + 1 ≤ 2 by omega); linarith [hsj.2]
      unfold CC at h1; rw [if_neg hj2] at h1
      unfold chkCurvFar at h1; simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
      have := cr_mem hm.2.2.2.1 (acc_mem hm hok).1
      have h0 := toR_lt h1.2
      rw [toR_zero] at h0
      exact lt_of_le_of_lt this.2 h0
  · intro s hs
    rw [kap s hs]
    obtain ⟨B, hb, hok, hm⟩ := hall s hs
    unfold chkCurvBase at hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have := cr_mem hm.2.2.2.2.1 (acc_mem hm hok).2.1
    have h0 := toR_lt hb.1.1.1.1; rw [toR_zero] at h0
    exact lt_of_le_of_lt this.2 h0
  · intro s hs
    rw [kap s hs]
    obtain ⟨B, hb, hok, hm⟩ := hall s hs
    unfold chkCurvBase at hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have := cr_mem hm.2.2.2.2.2 (acc_mem hm hok).2.2
    have h0 := toR_lt hb.1.1.1.2; rw [toR_zero] at h0
    exact lt_of_lt_of_le h0 this.1
  · intro s hs
    rw [vel s hs]
    obtain ⟨B, hb, -, hm⟩ := hall s hs
    unfold chkCurvBase at hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    exact lt_of_lt_of_le (toR_pos hb.1.1.2) hm.2.2.2.1.1.1
  · intro s hs
    rw [vel s hs]
    obtain ⟨B, hb, -, hm⟩ := hall s hs
    unfold chkCurvBase at hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have h0 := toR_lt hb.1.2; rw [toR_zero] at h0
    exact lt_of_le_of_lt hm.2.2.2.2.1.1.2 h0
  · intro s hs
    rw [vel s hs]
    obtain ⟨B, hb, -, hm⟩ := hall s hs
    unfold chkCurvBase at hb; simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have h0 := toR_lt hb.2; rw [toR_zero] at h0
    exact lt_of_le_of_lt hm.2.2.2.2.2.2.2 h0

lemma X0v0_pos : 0 < X0.v0.y.lo := by decide +kernel

theorem fig8_convex_of_cert (hc : Cert) (hcc : CCert) :
    ∃ x T, IsFigureEight 3 x T ∧
      ∃ K : Set ℂ, Convex ℝ K ∧ (interior K).Nonempty ∧ frontier K = x '' Set.Icc 0 (T / 2) := by
  obtain ⟨z, hz, hF⟩ := exists_zero hc
  obtain ⟨ε, hε, hsep⟩ := sep_nbhd hc hz
  have ha := arc hc hz hF hε hsep
  have hl := lobe hc hz
  refine ⟨_, _, figure_eight_of_arc ha hl, convex_of_arc ha hl (curvData hc hcc hz) ⟨?_, ?_⟩⟩
  · have := (curvData hc hcc hz).d0 0 ⟨le_rfl, τ0_pos.le⟩
    exact this
  · rw [lift_yz ⟨le_rfl, τ0_pos.le⟩, αz0]
    have hm := (X0_mem hz).2.2.2.1.2
    exact lt_of_lt_of_le (toR_pos X0v0_pos) hm.1

end Fig8C

-- ===== certificate from the kernel-checked chunks =====
namespace Fig8C

lemma run_add (d : HD) (chk : St → Bool) :
    ∀ m n x, run d chk (m + n) x = (run d chk m x).bind (run d chk n) := by
  intro m
  induction m with
  | zero => intro n x; simp [run]
  | succ m ih =>
    intro n x
    rw [Nat.succ_add]
    simp only [run]
    cases step d chk x with
    | none => rfl
    | some p => exact ih n p.2

theorem cert : Cert := by
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    interval_cases k
    · exact cert_chunk_0
    · exact cert_chunk_1
    · exact cert_chunk_2
    · exact cert_chunk_3
    · exact cert_chunk_4
    · exact cert_chunk_5
    · exact cert_chunk_6
    · exact cert_chunk_7
    · exact cert_chunk_8
    · exact cert_chunk_9
  · show run hd (fun _ => true) (100 + 100) Xpt = some Ppt1
    rw [run_add, cert_point_1, Option.bind_some]; exact cert_point_2
  · show run hd (fun _ => true) (100 + 100) Ppt1 = some Ppt2
    rw [run_add, cert_point_3, Option.bind_some]; exact cert_point_4

end Fig8C


namespace Fig8C

theorem ccert : CCert := by
  refine ⟨?_⟩
  intro k hk
  interval_cases k
  · exact curv_chunk_0
  · exact curv_chunk_1
  · exact curv_chunk_2
  · exact curv_chunk_3
  · exact curv_chunk_4
  · exact curv_chunk_5
  · exact curv_chunk_6
  · exact curv_chunk_7
  · exact curv_chunk_8
  · exact curv_chunk_9

end Fig8C

theorem solution : ∃ x T, Figure8.IsFigureEight 3 x T ∧
    ∃ K : Set ℂ, Convex ℝ K ∧ (interior K).Nonempty ∧ frontier K = x '' Set.Icc 0 (T / 2) :=
  Fig8C.fig8_convex_of_cert Fig8C.cert Fig8C.ccert
