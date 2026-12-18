-- Prove2me | solution 1 for NatInvMeasMWU.claim_5_3_2_params_exist
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:52:48.850033+00:00
-- url     : https://prove2.me/submissions/7a91f6c8-7898-418f-abad-4167f5626344

import Mathlib
import Definitions.hex_d1.hex_ef.Def_NatInvMeasMWU_MWU

set_option autoImplicit false

open Real Finset Filter Topology Set

namespace ParamAux
open NatInvMeasMWU

noncomputable def S (a y : ℝ) : ℝ := 1 / (Real.exp (-a * y) + 1)
noncomputable def dd (a : ℝ) : ℝ := Real.sqrt (1 / 4 - 1 / a)

theorem Fconj_eq (a b y : ℝ) : Fconj a b y = y + b - S a y := rfl

theorem dd_bounds (a : ℝ) (ha : 4 < a) : 0 < dd a ∧ dd a < 1 / 2 := by
  have h1 : 1 / a < 1 / 4 := by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h2 : 0 < 1 / a := by positivity
  refine ⟨Real.sqrt_pos.2 (by linarith), ?_⟩
  rw [dd, Real.sqrt_lt' (by norm_num)]
  nlinarith

theorem dd_mono {a a' : ℝ} (ha : 0 < a) (h : a ≤ a') : dd a ≤ dd a' := by
  apply Real.sqrt_le_sqrt
  have : 1 / a' ≤ 1 / a := one_div_le_one_div_of_le ha h
  linarith

theorem yr_eq (a : ℝ) : yr a = (1 / a) * Real.log ((1 / 2 + dd a) / (1 / 2 - dd a)) := by
  simp only [yr, toY, critR, dd]
  congr 2
  ring

theorem yl_eq (a : ℝ) (ha : 4 < a) : yl a = - yr a := by
  obtain ⟨h0, h1⟩ := dd_bounds a ha
  rw [yr_eq]
  simp only [yl, toY, critL]
  rw [show (1 : ℝ) - (1 / 2 - Real.sqrt (1 / 4 - 1 / a)) = 1 / 2 + dd a by simp [dd]; ring]
  rw [show (1 / 2 - Real.sqrt (1 / 4 - 1 / a)) = 1 / 2 - dd a by simp [dd]]
  rw [show (1 / 2 - dd a) / (1 / 2 + dd a) = ((1 / 2 + dd a) / (1 / 2 - dd a))⁻¹ from
    (inv_div _ _).symm, Real.log_inv]
  ring

theorem S_yr (a : ℝ) (ha : 4 < a) : S a (yr a) = 1 / 2 + dd a := by
  obtain ⟨h0, h1⟩ := dd_bounds a ha
  have ha0 : a ≠ 0 := by linarith
  have hR : 0 < (1 / 2 + dd a) / (1 / 2 - dd a) := div_pos (by linarith) (by linarith)
  have : -a * yr a = - Real.log ((1 / 2 + dd a) / (1 / 2 - dd a)) := by
    rw [yr_eq]; field_simp
  rw [S, this, Real.exp_neg, Real.exp_log hR]
  have hne : (1 / 2 - dd a) ≠ 0 := by linarith
  field_simp
  ring

theorem S_yl (a : ℝ) (ha : 4 < a) : S a (yl a) = 1 / 2 - dd a := by
  obtain ⟨h0, h1⟩ := dd_bounds a ha
  have ha0 : a ≠ 0 := by linarith
  have hR : 0 < (1 / 2 + dd a) / (1 / 2 - dd a) := div_pos (by linarith) (by linarith)
  have : -a * yl a = Real.log ((1 / 2 + dd a) / (1 / 2 - dd a)) := by
    rw [yl_eq a ha, yr_eq]; field_simp
  rw [S, this, Real.exp_log hR]
  have hne : (1 / 2 - dd a) ≠ 0 := by linarith
  rw [div_add_one hne, one_div_div]
  have : (1 / 2 + dd a + (1 / 2 - dd a)) = 1 := by ring
  rw [this, div_one]

/-- `F²(y_r) - y_l` in closed form. -/
theorem G1_eq (a b : ℝ) (ha : 4 < a) :
    (Fconj a b)^[2] (yr a) - yl a =
      2 * yr a + 2 * b - (1 / 2 + dd a) - S a (yr a + b - (1 / 2 + dd a)) := by
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id, Fconj_eq, S_yr a ha,
    yl_eq a ha]
  ring

noncomputable def Q1 (a b : ℝ) : ℝ := -yr a + b - (1 / 2 - dd a)
noncomputable def Q2 (a b : ℝ) : ℝ := Q1 a b + b - S a (Q1 a b)
noncomputable def Q3 (a b : ℝ) : ℝ := Q2 a b + b - S a (Q2 a b)

/-- `F³(y_l) - y_f` in closed form. -/
theorem G2_eq (a b : ℝ) (ha : 4 < a) :
    (Fconj a b)^[3] (yl a) - yf a b = Q3 a b - yf a b := by
  have h1 : Fconj a b (yl a) = Q1 a b := by
    rw [Fconj_eq, S_yl a ha, yl_eq a ha, Q1]
  simp only [Function.iterate_succ_apply', Function.iterate_zero, id, h1]
  rfl

/-! ### The logistic factor `S` -/

theorem S_pos (a y : ℝ) : 0 < S a y := by unfold S; positivity

theorem S_mono {a : ℝ} (ha : 0 < a) {y y' : ℝ} (h : y ≤ y') : S a y ≤ S a y' := by
  unfold S
  apply one_div_le_one_div_of_le (by positivity)
  have : Real.exp (-a * y') ≤ Real.exp (-a * y) := Real.exp_le_exp.2 (by nlinarith)
  linarith

theorem S_le_exp (a y : ℝ) : S a y ≤ Real.exp (a * y) := by
  unfold S
  have hE : 0 < Real.exp (-a * y) := Real.exp_pos _
  rw [div_le_iff₀ (by positivity)]
  have : Real.exp (a * y) * Real.exp (-a * y) = 1 := by
    rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (a * y)]

theorem S_ge_of (a y E : ℝ) (h : Real.exp (-a * y) ≤ E) : 1 / (1 + E) ≤ S a y := by
  unfold S
  have hE : 0 < Real.exp (-a * y) := Real.exp_pos _
  apply one_div_le_one_div_of_le (by positivity)
  linarith

theorem S_le_of (a y E : ℝ) (hE0 : 0 ≤ E) (h : E ≤ Real.exp (-a * y)) : S a y ≤ 1 / (1 + E) := by
  unfold S
  apply one_div_le_one_div_of_le (by positivity)
  linarith

theorem S_diff_le {a : ℝ} (ha : 0 < a) {u v : ℝ} (huv : u ≤ v) :
    S a v - S a u ≤ Real.exp (a * v) * (a * (v - u)) := by
  unfold S
  set X := Real.exp (-a * u) with hX
  set Y := Real.exp (-a * v) with hY
  have hX0 : 0 < X := Real.exp_pos _
  have hY0 : 0 < Y := Real.exp_pos _
  have hYX : Y ≤ X := Real.exp_le_exp.2 (by nlinarith)
  have hYinv : Real.exp (a * v) = 1 / Y := by
    rw [hY, eq_div_iff hY0.ne', ← Real.exp_add]; simp
  have hXinv : Real.exp (a * u) = 1 / X := by
    rw [hX, eq_div_iff hX0.ne', ← Real.exp_add]; simp
  -- step 1: S v - S u ≤ e^{av} - e^{au}
  have step1 : 1 / (Y + 1) - 1 / (X + 1) ≤ 1 / Y - 1 / X := by
    rw [div_sub_div _ _ (by positivity) (by positivity), div_sub_div _ _ hY0.ne' hX0.ne']
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_pos hX0 hY0, mul_nonneg (sub_nonneg.2 hYX) (add_pos hX0 hY0).le,
      mul_nonneg (mul_nonneg (sub_nonneg.2 hYX) hX0.le) hY0.le]
  -- step 2: e^{av} - e^{au} ≤ e^{av} (av - au)
  have step2 : Real.exp (a * v) - Real.exp (a * u) ≤ Real.exp (a * v) * (a * (v - u)) := by
    have h := Real.add_one_le_exp (a * u - a * v)
    have : Real.exp (a * u) = Real.exp (a * v) * Real.exp (a * u - a * v) := by
      rw [← Real.exp_add]; ring_nf
    rw [this]
    nlinarith [Real.exp_pos (a * v)]
  rw [← hYinv, ← hXinv] at step1
  linarith

/-! ### Exponential bounds from Taylor polynomials -/

theorem exp_le_of_taylor (r : ℝ) (m n : ℕ) (U1 U : ℝ) (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hn : 0 < n)
    (h1 : (∑ i ∈ range n, r ^ i / (i.factorial : ℝ)) + r ^ n * (n + 1) / (n.factorial * n) ≤ U1)
    (h2 : U1 ^ m ≤ U) : Real.exp (m * r) ≤ U := by
  rw [Real.exp_nat_mul]
  exact (pow_le_pow_left₀ (Real.exp_pos r).le ((Real.exp_bound' hr0 hr1 hn).trans h1) m).trans h2

theorem le_exp_of_taylor (r : ℝ) (m n : ℕ) (L1 L : ℝ) (hr0 : 0 ≤ r) (hL1 : 0 ≤ L1)
    (h1 : L1 ≤ ∑ i ∈ range n, r ^ i / (i.factorial : ℝ)) (h2 : L ≤ L1 ^ m) :
    L ≤ Real.exp (m * r) := by
  rw [Real.exp_nat_mul]
  exact h2.trans (pow_le_pow_left₀ hL1 (h1.trans (Real.sum_le_exp_of_nonneg hr0 n)) m)

theorem exp_neg_le_of (s L U : ℝ) (hL : 0 < L) (h : L ≤ Real.exp s) (hU : 1 / L ≤ U) :
    Real.exp (-s) ≤ U := by
  rw [Real.exp_neg, ← one_div]
  exact (one_div_le_one_div_of_le hL h).trans hU

theorem le_exp_neg_of (s L U : ℝ) (hU : Real.exp s ≤ U) (hL : L ≤ 1 / U) :
    L ≤ Real.exp (-s) := by
  rw [Real.exp_neg, ← one_div]
  exact hL.trans (one_div_le_one_div_of_le (Real.exp_pos s) hU)



/-! ### Bounds on `y_r` -/

theorem ratio_mono {d d' : ℝ} (h0 : 0 < d) (h : d ≤ d') (h1 : d' < 1 / 2) :
    (1 / 2 + d) / (1 / 2 - d) ≤ (1 / 2 + d') / (1 / 2 - d') := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

theorem yr_lower (a dl L : ℝ) (ha : 4 < a) (hdl0 : 0 < dl) (hdl : dl ≤ dd a)
    (hL : Real.exp L ≤ (1 / 2 + dl) / (1 / 2 - dl)) : (1 / a) * L ≤ yr a := by
  obtain ⟨h0, h1⟩ := dd_bounds a ha
  rw [yr_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.le_log_iff_exp_le (div_pos (by linarith) (by linarith))]
  exact hL.trans (ratio_mono hdl0 hdl h1)

theorem yr_upper (a dh L : ℝ) (ha : 4 < a) (hdh : dd a ≤ dh) (hdh1 : dh < 1 / 2)
    (hL : (1 / 2 + dh) / (1 / 2 - dh) ≤ Real.exp L) : yr a ≤ (1 / a) * L := by
  obtain ⟨h0, h1⟩ := dd_bounds a ha
  rw [yr_eq]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.log_le_iff_le_exp (div_pos (by linarith) (by linarith))]
  exact (ratio_mono h0 hdh hdh1).trans hL

/-! ### Signs of `G₁ = F²(y_r) - y_l` -/

theorem G1_neg (a b dl yh : ℝ) (ha : 4 < a) (hdl : dl ≤ dd a) (hyr : yr a ≤ yh)
    (hnum : 2 * yh + 2 * b - (1 / 2 + dl) ≤ 0) : (Fconj a b)^[2] (yr a) - yl a < 0 := by
  rw [G1_eq a b ha]
  have := S_pos a (yr a + b - (1 / 2 + dd a))
  linarith

theorem G1_pos (a b dl dh ylo yh vb E : ℝ) (ha : 4 < a) (hdl : dl ≤ dd a) (hdh : dd a ≤ dh)
    (hylo : ylo ≤ yr a) (hyh : yr a ≤ yh) (hvb : a * (yh + b - (1 / 2 + dl)) ≤ vb)
    (hE : Real.exp vb ≤ E) (hnum : 0 < 2 * ylo + 2 * b - (1 / 2 + dh) - E) :
    0 < (Fconj a b)^[2] (yr a) - yl a := by
  rw [G1_eq a b ha]
  have h1 := S_le_exp a (yr a + b - (1 / 2 + dd a))
  have h2 : Real.exp (a * (yr a + b - (1 / 2 + dd a))) ≤ Real.exp vb := by
    apply Real.exp_le_exp.2
    refine le_trans ?_ hvb
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    linarith
  linarith

theorem G1_strict (a dl yh B2 E : ℝ) (ha : 4 < a) (hdl : dl ≤ dd a) (hyh : yr a ≤ yh)
    (hE : Real.exp (a * (yh + B2 - (1 / 2 + dl))) ≤ E) (hnum : a * E < 2)
    (b b' : ℝ) (hbb : b < b') (hb' : b' ≤ B2) :
    (Fconj a b)^[2] (yr a) - yl a < (Fconj a b')^[2] (yr a) - yl a := by
  rw [G1_eq a b ha, G1_eq a b' ha]
  have ha0 : 0 < a := by linarith
  set P := yr a - (1 / 2 + dd a)
  have hd := S_diff_le ha0 (u := yr a + b - (1 / 2 + dd a)) (v := yr a + b' - (1 / 2 + dd a))
    (by linarith)
  have hexp : Real.exp (a * (yr a + b' - (1 / 2 + dd a))) ≤ E := by
    refine le_trans (Real.exp_le_exp.2 ?_) hE
    apply mul_le_mul_of_nonneg_left _ ha0.le
    linarith
  have hpos : 0 < a * (b' - b) := mul_pos ha0 (by linarith)
  have : S a (yr a + b' - (1 / 2 + dd a)) - S a (yr a + b - (1 / 2 + dd a)) ≤ E * (a * (b' - b)) := by
    refine hd.trans ?_
    have e : a * (yr a + b' - (1 / 2 + dd a) - (yr a + b - (1 / 2 + dd a))) = a * (b' - b) := by ring
    rw [e]
    exact mul_le_mul_of_nonneg_right hexp hpos.le
  nlinarith

/-! ### Bounds on `G₂ = F³(y_l) - y_f` at a fixed `a` -/

theorem odds_mono {s t : ℝ} (hs : 0 < s) (hst : s ≤ t) (ht : t < 1) : s / (1 - s) ≤ t / (1 - t) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

theorem G2_neg (A b dl dh ylo yh blo bhi t1lo E1 flo : ℝ) (hA : 4 < A)
    (hdl : dl ≤ dd A) (hdh : dd A ≤ dh) (hylo : ylo ≤ yr A) (hyh : yr A ≤ yh)
    (hb : blo ≤ b) (hb' : b ≤ bhi) (hblo : 0 < blo) (hbhi : bhi < 1)
    (ht1 : t1lo ≤ A * (-yh + blo - (1 / 2 - dl))) (hE1 : Real.exp (-t1lo) ≤ E1)
    (hf : Real.exp flo ≤ blo / (1 - blo))
    (hnum : (-ylo + bhi - (1 / 2 - dh)) + bhi - 1 / (1 + E1) + bhi - (1 / A) * flo < 0) :
    (Fconj A b)^[3] (yl A) - yf A b < 0 := by
  rw [G2_eq A b hA]
  have hA0 : 0 < A := by linarith
  -- Q1 bounds
  have hq1lo : -yh + blo - (1 / 2 - dl) ≤ Q1 A b := by unfold Q1; linarith
  have hq1hi : Q1 A b ≤ -ylo + bhi - (1 / 2 - dh) := by unfold Q1; linarith
  have hS1 : 1 / (1 + E1) ≤ S A (Q1 A b) := by
    apply S_ge_of
    refine le_trans (Real.exp_le_exp.2 ?_) hE1
    have : A * (-yh + blo - (1 / 2 - dl)) ≤ A * Q1 A b := mul_le_mul_of_nonneg_left hq1lo hA0.le
    linarith
  have hq2 : Q2 A b ≤ (-ylo + bhi - (1 / 2 - dh)) + bhi - 1 / (1 + E1) := by
    unfold Q2; linarith
  have hS2 := S_pos A (Q2 A b)
  have hq3 : Q3 A b ≤ (-ylo + bhi - (1 / 2 - dh)) + bhi - 1 / (1 + E1) + bhi := by
    unfold Q3; linarith
  have hyf : (1 / A) * flo ≤ yf A b := by
    simp only [yf, toY]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.le_log_iff_exp_le (div_pos (by linarith) (by linarith))]
    exact hf.trans (odds_mono hblo hb (by linarith))
  linarith

theorem G2_pos (A b dl dh ylo yh blo bhi t1lo E1 t1hi E2 t2hi E3 fhi : ℝ) (hA : 4 < A)
    (hdl : dl ≤ dd A) (hdh : dd A ≤ dh) (hylo : ylo ≤ yr A) (hyh : yr A ≤ yh)
    (hb : blo ≤ b) (hb' : b ≤ bhi) (hblo : 0 < blo) (hbhi : bhi < 1)
    (ht1 : t1lo ≤ A * (-yh + blo - (1 / 2 - dl))) (hE1 : Real.exp (-t1lo) ≤ E1)
    (ht1' : A * (-ylo + bhi - (1 / 2 - dh)) ≤ t1hi) (hE20 : 0 ≤ E2)
    (hE2 : E2 ≤ Real.exp (-t1hi))
    (ht2 : A * ((-ylo + bhi - (1 / 2 - dh)) + bhi - 1 / (1 + E1)) ≤ t2hi)
    (hE3 : Real.exp t2hi ≤ E3)
    (hf : bhi / (1 - bhi) ≤ Real.exp fhi)
    (hnum : 0 < (-yh + blo - (1 / 2 - dl)) + blo - 1 / (1 + E2) + blo - E3 - (1 / A) * fhi) :
    0 < (Fconj A b)^[3] (yl A) - yf A b := by
  rw [G2_eq A b hA]
  have hA0 : 0 < A := by linarith
  have hq1lo : -yh + blo - (1 / 2 - dl) ≤ Q1 A b := by unfold Q1; linarith
  have hq1hi : Q1 A b ≤ -ylo + bhi - (1 / 2 - dh) := by unfold Q1; linarith
  have hS1lo : 1 / (1 + E1) ≤ S A (Q1 A b) := by
    apply S_ge_of
    refine le_trans (Real.exp_le_exp.2 ?_) hE1
    have : A * (-yh + blo - (1 / 2 - dl)) ≤ A * Q1 A b := mul_le_mul_of_nonneg_left hq1lo hA0.le
    linarith
  have hS1hi : S A (Q1 A b) ≤ 1 / (1 + E2) := by
    apply S_le_of _ _ _ hE20
    refine hE2.trans (Real.exp_le_exp.2 ?_)
    have : A * Q1 A b ≤ A * (-ylo + bhi - (1 / 2 - dh)) := mul_le_mul_of_nonneg_left hq1hi hA0.le
    linarith
  have hq2lo : (-yh + blo - (1 / 2 - dl)) + blo - 1 / (1 + E2) ≤ Q2 A b := by
    unfold Q2; linarith
  have hq2hi : Q2 A b ≤ (-ylo + bhi - (1 / 2 - dh)) + bhi - 1 / (1 + E1) := by
    unfold Q2; linarith
  have hS2 : S A (Q2 A b) ≤ E3 := by
    refine (S_le_exp A _).trans (le_trans (Real.exp_le_exp.2 ?_) hE3)
    exact (mul_le_mul_of_nonneg_left hq2hi hA0.le).trans ht2
  have hq3 : (-yh + blo - (1 / 2 - dl)) + blo - 1 / (1 + E2) + blo - E3 ≤ Q3 A b := by
    unfold Q3; linarith
  have hyf : yf A b ≤ (1 / A) * fhi := by
    simp only [yf, toY]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    rw [Real.log_le_iff_le_exp (div_pos (by linarith) (by linarith))]
    exact (odds_mono (by linarith) hb' hbhi).trans hf
  linarith

/-! ### Continuity -/

theorem Fconj_contOn {s : Set ℝ} {u v w : ℝ → ℝ} (hu : ContinuousOn u s) (hv : ContinuousOn v s)
    (hw : ContinuousOn w s) : ContinuousOn (fun x => Fconj (u x) (v x) (w x)) s := by
  unfold Fconj
  refine (hw.add hv).sub (continuousOn_const.div ((Real.continuous_exp.comp_continuousOn
    (hu.neg.mul hw)).add continuousOn_const) (fun x _ => by positivity))

theorem yr_contOn : ContinuousOn yr (Ioi 4) := by
  have hdd : ContinuousOn dd (Ioi 4) := by
    unfold dd
    exact (continuousOn_const.sub (continuousOn_const.div continuousOn_id
      (fun x hx => by simp only [Set.mem_Ioi] at hx; positivity))).sqrt
  have : EqOn yr (fun a => (1 / a) * Real.log ((1 / 2 + dd a) / (1 / 2 - dd a))) (Ioi 4) :=
    fun a _ => yr_eq a
  refine ContinuousOn.congr ?_ this
  refine (continuousOn_const.div continuousOn_id (fun x hx => by
    simp only [Set.mem_Ioi] at hx; positivity)).mul ?_
  refine ContinuousOn.log ((continuousOn_const.add hdd).div (continuousOn_const.sub hdd)
    (fun x hx => by have := dd_bounds x hx; linarith)) (fun x hx => by
      have := dd_bounds x hx
      exact (div_pos (by linarith) (by linarith)).ne')

theorem yl_contOn : ContinuousOn yl (Ioi 4) :=
  yr_contOn.neg.congr (fun a ha => yl_eq a ha)

/-! ### The two equations as functions -/

noncomputable def G1f (a b : ℝ) : ℝ := (Fconj a b)^[2] (yr a) - yl a
noncomputable def G2f (a b : ℝ) : ℝ := (Fconj a b)^[3] (yl a) - yf a b

end ParamAux

open ParamAux NatInvMeasMWU


/-- Continuity of the root of a family of strictly increasing functions. -/
theorem cont_root {I : Set ℝ} {G : ℝ → ℝ → ℝ} {B1 B2 : ℝ} (β : ℝ → ℝ)
    (hβ : ∀ a ∈ I, β a ∈ Icc B1 B2 ∧ G a (β a) = 0)
    (hmono : ∀ a ∈ I, StrictMonoOn (G a) (Icc B1 B2))
    (hcont : ∀ b ∈ Icc B1 B2, ContinuousOn (fun a => G a b) I) : ContinuousOn β I := by
  intro a0 ha0
  obtain ⟨hb0, hG0⟩ := hβ a0 ha0
  rw [ContinuousWithinAt, tendsto_order]
  constructor
  · intro c hc
    by_cases hcB : c < B1
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact lt_of_lt_of_le hcB (hβ a ha).1.1
    push Not at hcB
    have hcI : c ∈ Icc B1 B2 := ⟨hcB, (le_of_lt hc).trans hb0.2⟩
    have hneg : G a0 c < 0 := hG0 ▸ hmono a0 ha0 hcI hb0 hc
    have hev : ∀ᶠ a in 𝓝[I] a0, G a c < 0 :=
      (hcont c hcI a0 ha0).eventually (gt_mem_nhds hneg)
    filter_upwards [hev, self_mem_nhdsWithin] with a h1 ha
    by_contra hle
    push Not at hle
    have := (hmono a ha).monotoneOn (hβ a ha).1 hcI hle
    rw [(hβ a ha).2] at this
    linarith
  · intro c hc
    by_cases hcB : B2 < c
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact lt_of_le_of_lt (hβ a ha).1.2 hcB
    push Not at hcB
    have hcI : c ∈ Icc B1 B2 := ⟨hb0.1.trans (le_of_lt hc), hcB⟩
    have hpos : 0 < G a0 c := hG0 ▸ hmono a0 ha0 hb0 hcI hc
    have hev : ∀ᶠ a in 𝓝[I] a0, 0 < G a c :=
      (hcont c hcI a0 ha0).eventually (lt_mem_nhds hpos)
    filter_upwards [hev, self_mem_nhdsWithin] with a h1 ha
    by_contra hle
    push Not at hle
    have := (hmono a ha).monotoneOn hcI (hβ a ha).1 hle
    rw [(hβ a ha).2] at this
    linarith

theorem iter2 (f : ℝ → ℝ) (y : ℝ) : f^[2] y = f (f y) := rfl
theorem iter3 (f : ℝ → ℝ) (y : ℝ) : f^[3] y = f (f (f y)) := rfl

theorem params_main : ∃ a b : ℝ, 55 / 2 ≤ a ∧ a ≤ 40 ∧ 1 / 4 ≤ b ∧ b ≤ 1 / 2 ∧
    (Fconj a b)^[2] (yr a) = yl a ∧ (Fconj a b)^[3] (yl a) = yf a b := by
  -- certified numerics
  have hdd1 : (116657065657/250000000000:ℝ) ≤ dd (31:ℝ) ∧ dd (31:ℝ) ≤ (466628262629/1000000000000:ℝ) := by
    unfold dd
    exact ⟨(Real.le_sqrt' (by norm_num)).2 (by norm_num), (Real.sqrt_le_left (by norm_num)).2 (by norm_num)⟩
  have hLlo1 : Real.exp (3366104641/1000000000:ℝ) ≤ (1 / 2 + (116657065657/250000000000:ℝ)) / (1 / 2 - (116657065657/250000000000:ℝ)) :=
    (show Real.exp (3366104641/1000000000:ℝ) ≤ (241657065657/8342934343:ℝ) from (show Real.exp (3366104641/1000000000:ℝ) ≤ (7241369021459/250000000000:ℝ) from by have h := exp_le_of_taylor (3366104641/7000000000:ℝ) 7 12 (323496876357/200000000000:ℝ) (7241369021459/250000000000:ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num); convert h using 2 <;> norm_num).trans (by norm_num)).trans (by norm_num)
  have hLhi1 : (1 / 2 + (466628262629/1000000000000:ℝ)) / (1 / 2 - (466628262629/1000000000000:ℝ)) ≤ Real.exp (841526161/250000000:ℝ) :=
    (show (1 / 2 + (466628262629/1000000000000:ℝ)) / (1 / 2 - (466628262629/1000000000000:ℝ)) ≤ (966628262629/33371737371:ℝ) by norm_num).trans (show (966628262629/33371737371:ℝ) ≤ Real.exp (841526161/250000000:ℝ) from (show (966628262629/33371737371:ℝ) ≤ (1448273808629/50000000000:ℝ) by norm_num).trans (show (1448273808629/50000000000:ℝ) ≤ Real.exp (841526161/250000000:ℝ) from by have h := le_exp_of_taylor (120218023/250000000:ℝ) 7 12 (1617484382477/1000000000000:ℝ) (1448273808629/50000000000:ℝ) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num); convert h using 2 <;> norm_num))
  have hdd2 : (29171211941/62500000000:ℝ) ≤ dd (311/10:ℝ) ∧ dd (311/10:ℝ) ≤ (466739391057/1000000000000:ℝ) := by
    unfold dd
    exact ⟨(Real.le_sqrt' (by norm_num)).2 (by norm_num), (Real.sqrt_le_left (by norm_num)).2 (by norm_num)⟩
  have hLlo2 : Real.exp (3369555173/1000000000:ℝ) ≤ (1 / 2 + (29171211941/62500000000:ℝ)) / (1 / 2 - (29171211941/62500000000:ℝ)) :=
    (show Real.exp (3369555173/1000000000:ℝ) ≤ (60421211941/2078788059:ℝ) from (show Real.exp (3369555173/1000000000:ℝ) ≤ (14532797510161/500000000000:ℝ) from by have h := exp_le_of_taylor (3369555173/7000000000:ℝ) 7 12 (1618281889987/1000000000000:ℝ) (14532797510161/500000000000:ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num); convert h using 2 <;> norm_num).trans (by norm_num)).trans (by norm_num)
  have hLhi2 : (1 / 2 + (466739391057/1000000000000:ℝ)) / (1 / 2 - (466739391057/1000000000000:ℝ)) ≤ Real.exp (421194397/125000000:ℝ) :=
    (show (1 / 2 + (466739391057/1000000000000:ℝ)) / (1 / 2 - (466739391057/1000000000000:ℝ)) ≤ (966739391057/33260608943:ℝ) by norm_num).trans (show (966739391057/33260608943:ℝ) ≤ Real.exp (421194397/125000000:ℝ) from (show (966739391057/33260608943:ℝ) ≤ (29065595107449/1000000000000:ℝ) by norm_num).trans (show (29065595107449/1000000000000:ℝ) ≤ Real.exp (421194397/125000000:ℝ) from by have h := le_exp_of_taylor (421194397/875000000:ℝ) 7 12 (40457047267/25000000000:ℝ) (29065595107449/1000000000000:ℝ) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num); convert h using 2 <;> norm_num))
  have hE14 : Real.exp (-14 : ℝ) ≤ (831529/1000000000000:ℝ) := by
    exact (show Real.exp (-14:ℝ) ≤ (831529/1000000000000:ℝ) from by
      have h := exp_neg_le_of (14:ℝ) (1202604284141735891/1000000000000:ℝ) (831529/1000000000000:ℝ) (by norm_num) (show (1202604284141735891/1000000000000:ℝ) ≤ Real.exp (14:ℝ) from (show (1202604284141735891/1000000000000:ℝ) ≤ Real.exp (14:ℝ) from by have h := le_exp_of_taylor (1/2:ℝ) 28 12 (1648721270699/1000000000000:ℝ) (1202604284141735891/1000000000000:ℝ) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num); convert h using 2 <;> norm_num)) (by norm_num); convert h using 2 <;> norm_num)
  set I : Set ℝ := Icc (31 : ℝ) (311 / 10) with hI
  have hI4 : ∀ a ∈ I, 4 < a := fun a ha => by linarith [ha.1]
  have hddlo : ∀ a ∈ I, (116657065657/250000000000:ℝ) ≤ dd a := fun a ha => hdd1.1.trans (dd_mono (by norm_num) ha.1)
  have hddhi : ∀ a ∈ I, dd a ≤ (466739391057/1000000000000:ℝ) := fun a ha =>
    (dd_mono (by linarith [ha.1]) ha.2).trans hdd2.2
  have hyrlo : ∀ a ∈ I, (1 / (311 / 10 : ℝ)) * (3366104641/1000000000:ℝ) ≤ yr a := fun a ha => by
    refine le_trans ?_ (yr_lower a _ _ (hI4 a ha) (by norm_num) (hddlo a ha) hLlo1)
    exact mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by linarith [ha.1]) ha.2) (by norm_num)
  have hyrhi : ∀ a ∈ I, yr a ≤ (1 / (31 : ℝ)) * (421194397/125000000:ℝ) := fun a ha => by
    refine le_trans (yr_upper a _ _ (hI4 a ha) (hddhi a ha) (by norm_num) hLhi2) ?_
    exact mul_le_mul_of_nonneg_right
      (one_div_le_one_div_of_le (by norm_num) ha.1) (by norm_num)
  -- exponent bound used for strict monotonicity and positivity at B2
  have hw : ∀ a ∈ I, a * ((1 / (31 : ℝ)) * (421194397/125000000:ℝ) + 38 / 100 - (1 / 2 + (116657065657/250000000000:ℝ))) ≤ -14 :=
    fun a ha => by nlinarith [ha.1]
  have hexpw : ∀ a ∈ I,
      Real.exp (a * ((1 / (31 : ℝ)) * (421194397/125000000:ℝ) + 38 / 100 - (1 / 2 + (116657065657/250000000000:ℝ)))) ≤ (831529/1000000000000:ℝ) :=
    fun a ha => (Real.exp_le_exp.2 (hw a ha)).trans hE14
  -- G1 facts
  have hmono : ∀ a ∈ I, StrictMonoOn (G1f a) (Icc (37 / 100 : ℝ) (38 / 100)) := by
    intro a ha b _ b' hb' hbb
    exact G1_strict a _ _ _ _ (hI4 a ha) (hddlo a ha) (hyrhi a ha) (hexpw a ha)
      (by nlinarith [ha.2]) b b' hbb hb'.2
  have hcontb : ∀ a, Continuous (fun b => G1f a b) := by
    intro a
    have h : ContinuousOn (fun b => G1f a b) univ := by
      unfold G1f
      simp only [iter2]
      refine ContinuousOn.sub ?_ continuousOn_const
      exact Fconj_contOn continuousOn_const continuousOn_id
        (Fconj_contOn continuousOn_const continuousOn_id continuousOn_const)
    exact continuousOn_univ.1 h
  have hconta : ∀ b, ContinuousOn (fun a => G1f a b) I := by
    intro b
    have hyr : ContinuousOn yr I := yr_contOn.mono fun a ha => hI4 a ha
    have hyl : ContinuousOn yl I := yl_contOn.mono fun a ha => hI4 a ha
    unfold G1f
    simp only [iter2]
    exact (Fconj_contOn continuousOn_id continuousOn_const
      (Fconj_contOn continuousOn_id continuousOn_const hyr)).sub hyl
  have hex : ∀ a ∈ I, ∃ b ∈ Icc (37 / 100 : ℝ) (38 / 100), G1f a b = 0 := by
    intro a ha
    have hn : G1f a (37 / 100) < 0 :=
      G1_neg a _ _ _ (hI4 a ha) (hddlo a ha) (hyrhi a ha) (by norm_num)
    have hp : 0 < G1f a (38 / 100) :=
      G1_pos a _ _ _ _ _ _ _ (hI4 a ha) (hddlo a ha) (hddhi a ha) (hyrlo a ha) (hyrhi a ha)
        (hw a ha) hE14 (by norm_num)
    obtain ⟨b, hb, hb0⟩ := intermediate_value_Icc (by norm_num) (hcontb a).continuousOn
      ⟨hn.le, hp.le⟩
    exact ⟨b, hb, hb0⟩
  choose! β hβ using hex
  have hβc : ContinuousOn β I := cont_root β hβ hmono (fun b _ => hconta b)
  -- enclosures of β at the endpoints
  have hroot_between : ∀ a ∈ I, ∀ lo hi : ℝ, lo ∈ Icc (37 / 100 : ℝ) (38 / 100) →
      hi ∈ Icc (37 / 100 : ℝ) (38 / 100) → G1f a lo < 0 → 0 < G1f a hi →
      lo ≤ β a ∧ β a ≤ hi := by
    intro a ha lo hi hlo hhi hn hp
    constructor
    · by_contra h; push Not at h
      have := (hmono a ha).monotoneOn (hβ a ha).1 hlo h.le
      rw [(hβ a ha).2] at this; linarith
    · by_contra h; push Not at h
      have := (hmono a ha).monotoneOn hhi (hβ a ha).1 h.le
      rw [(hβ a ha).2] at this; linarith
  have h31 : (31 : ℝ) ∈ I := ⟨le_rfl, by norm_num⟩
  have h311 : (311 / 10 : ℝ) ∈ I := ⟨by norm_num, le_rfl⟩
  have hyr31lo := yr_lower 31 _ _ (by norm_num) (by norm_num) hdd1.1 hLlo1
  have hyr31hi := yr_upper 31 _ _ (by norm_num) hdd1.2 (by norm_num) hLhi1
  have hyr311lo := yr_lower (311 / 10) _ _ (by norm_num) (by norm_num) hdd2.1 hLlo2
  have hyr311hi := yr_upper (311 / 10) _ _ (by norm_num) hdd2.2 (by norm_num) hLhi2
  have hvb1 : Real.exp (-7491/500:ℝ) ≤ (311459/1000000000000:ℝ) := (show Real.exp (-7491/500:ℝ) ≤ (311459/1000000000000:ℝ) from by
      have h := exp_neg_le_of (7491/500:ℝ) (3210701477274763077/1000000000000:ℝ) (311459/1000000000000:ℝ) (by norm_num) (show (3210701477274763077/1000000000000:ℝ) ≤ Real.exp (7491/500:ℝ) from (show (3210701477274763077/1000000000000:ℝ) ≤ Real.exp (7491/500:ℝ) from by have h := le_exp_of_taylor (2497/5000:ℝ) 30 12 (1647732334647/1000000000000:ℝ) (3210701477274763077/1000000000000:ℝ) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num); convert h using 2 <;> norm_num)) (by norm_num); convert h using 2 <;> norm_num)
  have hE11 : Real.exp (-(18039/2500:ℝ)) ≤ (183757361/250000000000:ℝ) := by
    have h := (show Real.exp (-18039/2500:ℝ) ≤ (183757361/250000000000:ℝ) from by
      have h := exp_neg_le_of (18039/2500:ℝ) (1360489717060079/1000000000000:ℝ) (183757361/250000000000:ℝ) (by norm_num) (show (1360489717060079/1000000000000:ℝ) ≤ Real.exp (18039/2500:ℝ) from (show (1360489717060079/1000000000000:ℝ) ≤ Real.exp (18039/2500:ℝ) from by have h := le_exp_of_taylor (6013/12500:ℝ) 15 12 (808877996923/500000000000:ℝ) (1360489717060079/1000000000000:ℝ) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num); convert h using 2 <;> norm_num)) (by norm_num); convert h using 2 <;> norm_num)
    convert h using 2 <;> norm_num
  have hf1 : Real.exp (-512020471/1000000000:ℝ) ≤ (1171/3125:ℝ) / (1 - (1171/3125:ℝ)) :=
    (show Real.exp (-512020471/1000000000:ℝ) ≤ (1171/1954:ℝ) from by
      have h := exp_neg_le_of (512020471/1000000000:ℝ) (104291204307/62500000000:ℝ) (1171/1954:ℝ) (by norm_num) (show (104291204307/62500000000:ℝ) ≤ Real.exp (512020471/1000000000:ℝ) from (show (104291204307/62500000000:ℝ) ≤ Real.exp (512020471/1000000000:ℝ) from by have h := le_exp_of_taylor (512020471/2000000000:ℝ) 2 12 (645882974871/500000000000:ℝ) (104291204307/62500000000:ℝ) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num); convert h using 2 <;> norm_num)) (by norm_num); convert h using 2 <;> norm_num).trans (by norm_num)
  have hvb2 : Real.exp (-1879/125:ℝ) ≤ (296269/1000000000000:ℝ) := (show Real.exp (-1879/125:ℝ) ≤ (296269/1000000000000:ℝ) from by
      have h := exp_neg_le_of (1879/125:ℝ) (1687658831088811653/500000000000:ℝ) (296269/1000000000000:ℝ) (by norm_num) (show (1687658831088811653/500000000000:ℝ) ≤ Real.exp (1879/125:ℝ) from (show (1687658831088811653/500000000000:ℝ) ≤ Real.exp (1879/125:ℝ) from by have h := le_exp_of_taylor (1879/3875:ℝ) 31 12 (812008919111/500000000000:ℝ) (1687658831088811653/500000000000:ℝ) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num); convert h using 2 <;> norm_num)) (by norm_num); convert h using 2 <;> norm_num)
  have hE12 : Real.exp (-(72589/10000:ℝ)) ≤ (17597047/25000000000:ℝ) := by
    have h := (show Real.exp (-72589/10000:ℝ) ≤ (17597047/25000000000:ℝ) from by
      have h := exp_neg_le_of (72589/10000:ℝ) (284138583028503/200000000000:ℝ) (17597047/25000000000:ℝ) (by norm_num) (show (284138583028503/200000000000:ℝ) ≤ Real.exp (72589/10000:ℝ) from (show (284138583028503/200000000000:ℝ) ≤ Real.exp (72589/10000:ℝ) from by have h := le_exp_of_taylor (72589/150000:ℝ) 15 12 (1622432662893/1000000000000:ℝ) (284138583028503/200000000000:ℝ) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num); convert h using 2 <;> norm_num)) (by norm_num); convert h using 2 <;> norm_num)
    convert h using 2 <;> norm_num
  have hE22 : (140677867/200000000000:ℝ) ≤ Real.exp (-(18149/2500:ℝ)) := by
    have h := (show (140677867/200000000000:ℝ) ≤ Real.exp (-18149/2500:ℝ) from by
      have h := le_exp_neg_of (18149/2500:ℝ) (140677867/200000000000:ℝ) (355421937090281/250000000000:ℝ) (show Real.exp (18149/2500:ℝ) ≤ (355421937090281/250000000000:ℝ) from (show Real.exp (18149/2500:ℝ) ≤ (355421937090281/250000000000:ℝ) from by have h := exp_le_of_taylor (18149/37500:ℝ) 15 12 (811254189093/500000000000:ℝ) (355421937090281/250000000000:ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num); convert h using 2 <;> norm_num)) (by norm_num); convert h using 2 <;> norm_num)
    convert h using 2 <;> norm_num
  have hE32 : Real.exp (-2431/200:ℝ) ≤ (5261997/1000000000000:ℝ) := (show Real.exp (-2431/200:ℝ) ≤ (5261997/1000000000000:ℝ) from by
      have h := exp_neg_le_of (2431/200:ℝ) (95020963953104079/500000000000:ℝ) (5261997/1000000000000:ℝ) (by norm_num) (show (95020963953104079/500000000000:ℝ) ≤ Real.exp (2431/200:ℝ) from (show (95020963953104079/500000000000:ℝ) ≤ Real.exp (2431/200:ℝ) from by have h := le_exp_of_taylor (2431/5000:ℝ) 25 12 (203265648591/125000000000:ℝ) (95020963953104079/500000000000:ℝ) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num); convert h using 2 <;> norm_num)) (by norm_num); convert h using 2 <;> norm_num)
  have hf2 : (375033/1000000:ℝ) / (1 - (375033/1000000:ℝ)) ≤ Real.exp (-20427393/40000000:ℝ) :=
    (show (375033/1000000:ℝ) / (1 - (375033/1000000:ℝ)) ≤ (375033/624967:ℝ) by norm_num).trans (show (375033/624967:ℝ) ≤ Real.exp (-20427393/40000000:ℝ) from by
      have h := le_exp_neg_of (20427393/40000000:ℝ) (375033/624967:ℝ) (1666432018579/1000000000000:ℝ) (show Real.exp (20427393/40000000:ℝ) ≤ (1666432018579/1000000000000:ℝ) from (show Real.exp (20427393/40000000:ℝ) ≤ (1666432018579/1000000000000:ℝ) from by have h := exp_le_of_taylor (20427393/80000000:ℝ) 2 12 (1290903566723/1000000000000:ℝ) (1666432018579/1000000000000:ℝ) (by norm_num) (by norm_num) (by norm_num) (by norm_num [Finset.sum_range_succ, Nat.factorial]) (by norm_num); convert h using 2 <;> norm_num)) (by norm_num); convert h using 2 <;> norm_num)
  have hβ1 : (1171/3125:ℝ) ≤ β 31 ∧ β 31 ≤ (18737/50000:ℝ) :=
    hroot_between 31 h31 _ _ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (G1_neg 31 _ _ _ (by norm_num) hdd1.1 hyr31hi (by norm_num))
      (G1_pos 31 _ _ _ _ _ _ _ (by norm_num) hdd1.1 hdd1.2 hyr31lo hyr31hi
        (by norm_num) hvb1 (by norm_num))
  have hβ2 : (375013/1000000:ℝ) ≤ β (311 / 10) ∧ β (311 / 10) ≤ (375033/1000000:ℝ) :=
    hroot_between (311 / 10) h311 _ _ ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩
      (G1_neg (311 / 10) _ _ _ (by norm_num) hdd2.1 hyr311hi (by norm_num))
      (G1_pos (311 / 10) _ _ _ _ _ _ _ (by norm_num) hdd2.1 hdd2.2 hyr311lo hyr311hi
        (by norm_num) hvb2 (by norm_num))
  have hg1 : G2f 31 (β 31) < 0 :=
    G2_neg 31 (β 31) _ _ _ _ _ _ _ _ _ (by norm_num) hdd1.1 hdd1.2 hyr31lo hyr31hi
      hβ1.1 hβ1.2 (by norm_num) (by norm_num) (by norm_num) hE11 hf1 (by norm_num)
  have hg2 : 0 < G2f (311 / 10) (β (311 / 10)) :=
    G2_pos (311 / 10) (β (311 / 10)) _ _ _ _ _ _ _ _ _ _ _ _ _ (by norm_num) hdd2.1 hdd2.2
      hyr311lo hyr311hi hβ2.1 hβ2.2 (by norm_num) (by norm_num) (by norm_num) hE12
      (by norm_num) (by norm_num) hE22 (by norm_num) hE32 hf2 (by norm_num)
  -- continuity of g
  have hgc : ContinuousOn (fun a => G2f a (β a)) I := by
    have hyl : ContinuousOn yl I := yl_contOn.mono fun a ha => hI4 a ha
    unfold G2f
    simp only [iter3]
    refine (Fconj_contOn continuousOn_id hβc (Fconj_contOn continuousOn_id hβc
      (Fconj_contOn continuousOn_id hβc hyl))).sub ?_
    unfold yf toY
    refine ContinuousOn.mul ?_ ?_
    · exact continuousOn_const.div continuousOn_id fun a ha => by linarith [hI4 a ha]
    · refine ContinuousOn.log ?_ ?_
      · refine hβc.div (continuousOn_const.sub hβc) ?_
        intro a ha; have := (hβ a ha).1.2; norm_num at this ⊢; linarith
      · intro a ha
        have h1 := (hβ a ha).1.1; have h2 := (hβ a ha).1.2
        apply ne_of_gt; apply div_pos <;> norm_num at h1 h2 ⊢ <;> linarith
  obtain ⟨a, ha, hga⟩ := intermediate_value_Icc (by norm_num : (31 : ℝ) ≤ 311 / 10) hgc
    ⟨hg1.le, hg2.le⟩
  have hb := (hβ a ha).1
  refine ⟨a, β a, by linarith [ha.1], by linarith [ha.2], by linarith [hb.1],
    by linarith [hb.2], ?_, ?_⟩
  · exact sub_eq_zero.1 (hβ a ha).2
  · exact sub_eq_zero.1 hga

theorem solution :
    ∃ a b : ℝ, 55 / 2 ≤ a ∧ a ≤ 40 ∧ 1 / 4 ≤ b ∧ b ≤ 1 / 2 ∧
      (Fconj a b)^[2] (yr a) = yl a ∧ (Fconj a b)^[3] (yl a) = yf a b :=
  params_main
