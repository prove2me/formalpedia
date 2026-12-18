-- Prove2me | solution 1 for NatInvMeasMWU.claim_5_3_2_local_inverse
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T08:28:59.92349+00:00
-- url     : https://prove2.me/submissions/5c314535-2bdb-422b-b7ea-efb56e7f436d

import Theorems.hex_d5.hex_be.Thm_NatInvMeasMWU_claim_5_3_2_core_facts

set_option autoImplicit false

open Real Set Finset Metric

namespace LocAux
open NatInvMeasMWU

noncomputable def S (a y : ℝ) : ℝ := 1 / (Real.exp (-a * y) + 1)
noncomputable def dd (a : ℝ) : ℝ := Real.sqrt (1 / 4 - 1 / a)

theorem Fconj_eq (a b y : ℝ) : Fconj a b y = y + b - S a y := rfl

theorem S_pos (a y : ℝ) : 0 < S a y := by unfold S; positivity

theorem S_lt_one (a y : ℝ) : S a y < 1 := by
  unfold S
  rw [div_lt_one (by positivity)]
  linarith [Real.exp_pos (-a * y)]

theorem S_strictMono {a : ℝ} (ha : 0 < a) : StrictMono (S a) := by
  intro y y' h
  unfold S
  apply one_div_lt_one_div_of_lt (by positivity)
  have : Real.exp (-a * y') < Real.exp (-a * y) := Real.exp_lt_exp.2 (by nlinarith)
  linarith

theorem hasDerivAt_S (a y : ℝ) : HasDerivAt (S a) (a * S a y * (1 - S a y)) y := by
  have hE : HasDerivAt (fun y => Real.exp (-a * y) + 1) (Real.exp (-a * y) * (-a)) y := by
    have := ((hasDerivAt_id y).const_mul (-a)).exp
    simpa using this.add_const 1
  have hne : Real.exp (-a * y) + 1 ≠ 0 := by positivity
  have h := hE.inv hne
  refine (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z => ?_)).congr_deriv ?_
  · simp [S]
  · simp only [S]
    field_simp
    ring

theorem hasDerivAt_F (a b y : ℝ) :
    HasDerivAt (Fconj a b) (1 - a * (S a y * (1 - S a y))) y := by
  have h : HasDerivAt (fun z => z + b - S a z) (1 - a * S a y * (1 - S a y)) y :=
    ((hasDerivAt_id' y).add_const b).sub (hasDerivAt_S a y)
  exact h.congr_deriv (by ring)

theorem dd_bounds (a : ℝ) (ha : 4 < a) : 0 < dd a ∧ dd a < 1 / 2 := by
  have h1 : 1 / a < 1 / 4 := by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  have h2 : 0 < 1 / a := by positivity
  refine ⟨Real.sqrt_pos.2 (by linarith), ?_⟩
  rw [dd, Real.sqrt_lt' (by norm_num)]
  nlinarith

theorem dd_sq (a : ℝ) (ha : 4 < a) : dd a ^ 2 = 1 / 4 - 1 / a := by
  have h1 : 1 / a < 1 / 4 := by rw [div_lt_div_iff₀ (by linarith) (by norm_num)]; linarith
  rw [dd, Real.sq_sqrt (by linarith)]

theorem dd_lower (a : ℝ) (ha : 55 / 2 ≤ a) : (4622 : ℝ) / 10000 ≤ dd a := by
  rw [dd]
  apply Real.le_sqrt_of_sq_le
  have : 1 / a ≤ 2 / 55 := by
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
  nlinarith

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

theorem S_yf (a b : ℝ) (ha : 0 < a) (hb0 : 0 < b) (hb1 : b < 1) : S a (yf a b) = b := by
  have hr : 0 < b / (1 - b) := div_pos hb0 (by linarith)
  have : -a * yf a b = - Real.log (b / (1 - b)) := by
    simp only [yf, toY]; field_simp
  rw [S, this, Real.exp_neg, Real.exp_log hr]
  have : (1 - b) ≠ 0 := by linarith
  field_simp
  ring

theorem le_exp_of_taylor (r : ℝ) (m n : ℕ) (L1 L : ℝ) (hr0 : 0 ≤ r) (hL1 : 0 ≤ L1)
    (h1 : L1 ≤ ∑ i ∈ range n, r ^ i / (i.factorial : ℝ)) (h2 : L ≤ L1 ^ m) :
    L ≤ Real.exp (m * r) := by
  rw [Real.exp_nat_mul]
  exact h2.trans (pow_le_pow_left₀ hL1 (h1.trans (Real.sum_le_exp_of_nonneg hr0 n)) m)

theorem log_bound : Real.log (55 / 2) < 332 / 100 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h := le_exp_of_taylor (83 / 100) 4 10 (2293 / 1000) (2751 / 100) (by norm_num) (by norm_num)
    (by simp [Finset.sum_range_succ, Nat.factorial]; norm_num) (by norm_num)
  have e : ((4 : ℕ) : ℝ) * (83 / 100) = 332 / 100 := by norm_num
  rw [e] at h
  linarith

theorem yr_pos (a : ℝ) (ha : 4 < a) : 0 < yr a := by
  obtain ⟨h0, h1⟩ := dd_bounds a ha
  rw [yr_eq]
  apply mul_pos (by positivity)
  apply Real.log_pos
  rw [one_lt_div (by linarith)]
  linarith

theorem yr_upper (a : ℝ) (ha₁ : 55 / 2 ≤ a) : yr a < 1208 / 10000 := by
  have ha : 4 < a := by linarith
  obtain ⟨h0, h1⟩ := dd_bounds a ha
  have hsq := dd_sq a ha
  have hR : (1 / 2 + dd a) / (1 / 2 - dd a) < a := by
    rw [div_lt_iff₀ (by linarith)]
    have : (1 / 2 + dd a) * (1 / 2 - dd a) = 1 / a := by nlinarith
    have ha0 : 0 < a := by linarith
    have : a * (1 / 2 - dd a) * (1 / 2 + dd a) = 1 := by
      field_simp at this ⊢; nlinarith
    nlinarith
  have hpos : 0 < (1 / 2 + dd a) / (1 / 2 - dd a) := div_pos (by linarith) (by linarith)
  have hlog : Real.log ((1 / 2 + dd a) / (1 / 2 - dd a)) < Real.log a :=
    Real.log_lt_log hpos hR
  have hla : Real.log a ≤ Real.log (55 / 2) + (a / (55 / 2) - 1) := by
    have := Real.log_le_sub_one_of_pos (show 0 < a / (55 / 2) by positivity)
    rw [Real.log_div (by linarith) (by norm_num)] at this
    linarith
  have hl := log_bound
  rw [yr_eq]
  have ha0 : 0 < a := by linarith
  rw [one_div_mul_eq_div, div_lt_iff₀ ha0]
  nlinarith

theorem yf_nonpos (a b : ℝ) (ha : 0 < a) (hb0 : 0 < b) (hb : b ≤ 1 / 2) : yf a b ≤ 0 := by
  simp only [yf, toY]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  apply Real.log_nonpos (div_pos hb0 (by linarith)).le
  rw [div_le_one (by linarith)]; linarith

theorem yl_lt_yf (a b : ℝ) (ha : 4 < a) (hb : 1 / 4 ≤ b) (hb1 : b < 1) (hd : 1 / 4 < dd a) :
    yl a < yf a b := by
  obtain ⟨h0, h1⟩ := dd_bounds a ha
  rw [yl_eq a ha, yr_eq]
  simp only [yf, toY]
  rw [← mul_neg, ← Real.log_inv, inv_div]
  apply mul_lt_mul_of_pos_left _ (by positivity)
  apply Real.log_lt_log (div_pos (by linarith) (by linarith))
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- `S(1-S) < 1/a` outside `[y_l, y_r]`, `> 1/a` inside. -/
theorem D1_pos_left (a y : ℝ) (ha : 4 < a) (hy : y < yl a) :
    0 < 1 - a * (S a y * (1 - S a y)) := by
  obtain ⟨h0, h1⟩ := dd_bounds a ha
  have hsq := dd_sq a ha
  have hS : S a y < 1 / 2 - dd a := by
    rw [← S_yl a ha]; exact S_strictMono (by linarith) hy
  have hS0 := S_pos a y
  have : S a y * (1 - S a y) < 1 / a := by nlinarith
  have ha0 : 0 < a := by linarith
  have := mul_lt_mul_of_pos_left this ha0
  rw [mul_one_div_cancel ha0.ne'] at this
  linarith

theorem D1_pos_right (a y : ℝ) (ha : 4 < a) (hy : yr a < y) :
    0 < 1 - a * (S a y * (1 - S a y)) := by
  obtain ⟨h0, h1⟩ := dd_bounds a ha
  have hsq := dd_sq a ha
  have hS : 1 / 2 + dd a < S a y := by
    rw [← S_yr a ha]; exact S_strictMono (by linarith) hy
  have hS1 := S_lt_one a y
  have : S a y * (1 - S a y) < 1 / a := by nlinarith
  have ha0 : 0 < a := by linarith
  have := mul_lt_mul_of_pos_left this ha0
  rw [mul_one_div_cancel ha0.ne'] at this
  linarith

theorem D1_neg_mid (a y : ℝ) (ha : 4 < a) (hy1 : yl a < y) (hy2 : y < yr a) :
    1 - a * (S a y * (1 - S a y)) < 0 := by
  obtain ⟨h0, h1⟩ := dd_bounds a ha
  have hsq := dd_sq a ha
  have hS1 : 1 / 2 - dd a < S a y := by
    rw [← S_yl a ha]; exact S_strictMono (by linarith) hy1
  have hS2 : S a y < 1 / 2 + dd a := by
    rw [← S_yr a ha]; exact S_strictMono (by linarith) hy2
  have : 1 / a < S a y * (1 - S a y) := by nlinarith
  have ha0 : 0 < a := by linarith
  have := mul_lt_mul_of_pos_left this ha0
  rw [mul_one_div_cancel ha0.ne'] at this
  linarith

theorem F_cont (a b : ℝ) : Continuous (Fconj a b) :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_F a b y).continuousAt

theorem F_mono_left (a b : ℝ) (ha : 4 < a) : StrictMonoOn (Fconj a b) (Iic (yl a)) := by
  apply strictMonoOn_of_deriv_pos (convex_Iic _) (F_cont a b).continuousOn
  intro x hx
  rw [interior_Iic] at hx
  rw [(hasDerivAt_F a b x).deriv]
  exact D1_pos_left a x ha hx

theorem F_mono_right (a b : ℝ) (ha : 4 < a) : StrictMonoOn (Fconj a b) (Ici (yr a)) := by
  apply strictMonoOn_of_deriv_pos (convex_Ici _) (F_cont a b).continuousOn
  intro x hx
  rw [interior_Ici] at hx
  rw [(hasDerivAt_F a b x).deriv]
  exact D1_pos_right a x ha hx

theorem F_anti_mid (a b : ℝ) (ha : 4 < a) : StrictAntiOn (Fconj a b) (Icc (yl a) (yr a)) := by
  apply strictAntiOn_of_deriv_neg (convex_Icc _ _) (F_cont a b).continuousOn
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_F a b x).deriv]
  exact D1_neg_mid a x ha hx.1 hx.2


/-! ### Second derivative -/

noncomputable def D1 (a y : ℝ) : ℝ := 1 - a * (S a y * (1 - S a y))
noncomputable def D2 (a y : ℝ) : ℝ := -a ^ 2 * (S a y * (1 - S a y)) * (1 - 2 * S a y)

theorem hasDerivAt_D1 (a y : ℝ) : HasDerivAt (D1 a) (D2 a y) y := by
  have hS := hasDerivAt_S a y
  have h : HasDerivAt (fun z => 1 - a * (S a z * (1 - S a z)))
      (0 - a * (a * S a y * (1 - S a y) * (1 - S a y) + S a y * (0 - a * S a y * (1 - S a y)))) y :=
    (hasDerivAt_const y (1 : ℝ)).sub ((hS.mul ((hasDerivAt_const y (1 : ℝ)).sub hS)).const_mul a)
  exact h.congr_deriv (by simp only [D2]; ring)

theorem S_cont (a : ℝ) : Continuous (S a) :=
  continuous_iff_continuousAt.2 fun y => (hasDerivAt_S a y).continuousAt

theorem D2_cont (a : ℝ) : Continuous (D2 a) := by
  have := S_cont a
  unfold D2
  fun_prop

theorem hasDerivAt_F' (a b y : ℝ) : HasDerivAt (Fconj a b) (D1 a y) y := hasDerivAt_F a b y

/-! ### Generic local estimates -/

theorem mono_of_hasDeriv (f f' : ℝ → ℝ) (u v : ℝ) (huv : u ≤ v)
    (hf : ∀ t ∈ Icc u v, HasDerivAt f (f' t) t) (hpos : ∀ t ∈ Icc u v, 0 ≤ f' t) : f u ≤ f v := by
  have hmono : MonotoneOn f (Icc u v) := by
    apply monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc u v) (f' := f')
    · intro t ht
      exact (hf t ht).continuousAt.continuousWithinAt
    · intro t ht
      exact (hf t (interior_subset ht)).hasDerivWithinAt
    · intro t ht
      exact hpos t (interior_subset ht)
  exact hmono ⟨le_refl u, huv⟩ ⟨huv, le_refl v⟩ huv

theorem lin_bound (g : ℝ → ℝ) (g' q : ℝ) (h : HasDerivAt g g' q) (hne : g' ≠ 0) :
    ∃ r > 0, ∀ x, |x - q| < r → |g'| / 2 * |x - q| ≤ |g x - g q| := by
  have hc : 0 < |g'| / 2 := by have := abs_pos.2 hne; linarith
  have := (hasDerivAt_iff_isLittleO.1 h).def hc
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.1 this
  refine ⟨r, hr, fun x hx => ?_⟩
  have h1 := hball (show dist x q < r by rw [Real.dist_eq]; exact hx)
  simp only [Real.norm_eq_abs, smul_eq_mul] at h1
  have h2 : |g' * (x - q)| = |g'| * |x - q| := abs_mul _ _
  have h3 := abs_sub_abs_le_abs_sub (g' * (x - q)) (g x - g q)
  have h4 : |g' * (x - q) - (g x - g q)| = |g x - g q - (x - q) * g'| := by
    rw [← abs_neg]; congr 1; ring
  rw [h4, h2] at h3
  nlinarith [abs_nonneg (x - q)]

theorem quad_bound (g g1 g2 : ℝ → ℝ) (q r κ : ℝ) (hg : ∀ t, HasDerivAt g (g1 t) t)
    (hg1 : ∀ t, HasDerivAt g1 (g2 t) t) (h0 : g1 q = 0) (h2 : ∀ t, |t - q| < r → 2 * κ ≤ g2 t) :
    ∀ x, |x - q| < r → κ * (x - q) ^ 2 ≤ g x - g q := by
  intro x hx
  rcases le_total q x with hqx | hxq
  · have step1 : ∀ t ∈ Icc q x, 2 * κ * (t - q) ≤ g1 t := by
      intro t ht
      have := mono_of_hasDeriv (fun s => g1 s - 2 * κ * s) (fun s => g2 s - 2 * κ) q t ht.1
        (fun s _ => (hg1 s).sub ((hasDerivAt_id s).const_mul (2 * κ)) |>.congr_deriv (by simp))
        (fun s hs => by
          have : |s - q| < r := by
            rw [abs_of_nonneg (by linarith [hs.1])]
            have : |x - q| = x - q := abs_of_nonneg (by linarith)
            linarith [hs.2, ht.2]
          linarith [h2 s this])
      linarith
    have := mono_of_hasDeriv (fun s => g s - κ * (s - q) ^ 2) (fun s => g1 s - 2 * κ * (s - q)) q x
      hqx (fun s _ => by
        have h' : HasDerivAt (fun s => (s - q) ^ 2) (2 * (s - q)) s :=
          ((((hasDerivAt_id' s).sub_const q).mul ((hasDerivAt_id' s).sub_const q)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun y => by simp only [Pi.mul_apply]; ring)).congr_deriv
            (by ring)
        exact ((hg s).sub (h'.const_mul κ)).congr_deriv (by ring))
      (fun s hs => by linarith [step1 s hs])
    linarith
  · have step1 : ∀ t ∈ Icc x q, g1 t ≤ 2 * κ * (t - q) := by
      intro t ht
      have := mono_of_hasDeriv (fun s => g1 s - 2 * κ * s) (fun s => g2 s - 2 * κ) t q ht.2
        (fun s _ => (hg1 s).sub ((hasDerivAt_id s).const_mul (2 * κ)) |>.congr_deriv (by simp))
        (fun s hs => by
          have : |s - q| < r := by
            rw [abs_of_nonpos (by linarith [hs.2])]
            have : |x - q| = q - x := by rw [abs_of_nonpos (by linarith)]; ring
            linarith [hs.1, ht.1]
          linarith [h2 s this])
      linarith
    have := mono_of_hasDeriv (fun s => κ * (s - q) ^ 2 - g s) (fun s => 2 * κ * (s - q) - g1 s) x q
      hxq (fun s _ => by
        have h' : HasDerivAt (fun s => (s - q) ^ 2) (2 * (s - q)) s :=
          ((((hasDerivAt_id' s).sub_const q).mul ((hasDerivAt_id' s).sub_const q)).congr_of_eventuallyEq
            (Filter.Eventually.of_forall fun y => by simp only [Pi.mul_apply]; ring)).congr_deriv
            (by ring)
        exact ((h'.const_mul κ).sub (hg s)).congr_deriv (by ring))
      (fun s hs => by linarith [step1 s hs])
    linarith

theorem sep (g : ℝ → ℝ) (hg : Continuous g) (u v p : ℝ) (U : Set ℝ) (hU : IsOpen U)
    (hpre : ∀ x ∈ Icc u v, g x = p → x ∈ U) :
    ∃ m > 0, ∀ x ∈ Icc u v, x ∉ U → m ≤ |g x - p| := by
  have hc : IsCompact (Icc u v \ U) := isCompact_Icc.diff hU
  rcases (Icc u v \ U).eq_empty_or_nonempty with he | hne
  · refine ⟨1, one_pos, fun x hx hxU => ?_⟩
    have : x ∈ Icc u v \ U := ⟨hx, hxU⟩
    rw [he] at this; exact this.elim
  obtain ⟨x0, hx0, hmin⟩ := hc.exists_isMinOn hne
    ((continuous_abs.comp (hg.sub continuous_const)).continuousOn)
  refine ⟨|g x0 - p|, ?_, fun x hx hxU => hmin ⟨hx, hxU⟩⟩
  apply abs_pos.2
  intro h
  exact hx0.2 (hpre x0 hx0.1 (by linarith))

theorem quad_to_ball (κ s d C : ℝ) (hκ : 0 < κ) (h : κ * d ^ 2 < s) (hC : 1 / √κ ≤ C) :
    |d| < C * √s := by
  have hs : 0 < s := lt_of_le_of_lt (by positivity) h
  have h1 : d ^ 2 < s / κ := by rw [lt_div_iff₀ hκ]; linarith
  have h2 : |d| < √(s / κ) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) h1
  rw [Real.sqrt_div hs.le] at h2
  have h3 : √s / √κ = 1 / √κ * √s := by ring
  rw [h3] at h2
  exact lt_of_lt_of_le h2 (mul_le_mul_of_nonneg_right hC (Real.sqrt_nonneg _))

theorem lin_to_ball (c s d C : ℝ) (hc : 0 < c) (h : c * |d| < s) (hC : 1 / c ≤ C) :
    |d| < C * s := by
  have hs : 0 < s := lt_of_le_of_lt (by positivity) h
  have h1 : |d| < s / c := by rw [lt_div_iff₀ hc]; linarith
  have h3 : s / c = 1 / c * s := by ring
  rw [h3] at h1
  exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right hC hs.le)

end LocAux


open LocAux NatInvMeasMWU in
theorem solution (a b : ℝ) (ha₁ : 55 / 2 ≤ a) (ha₂ : a ≤ 40) (hb₁ : 1 / 4 ≤ b)
    (hb₂ : b ≤ 1 / 2) (h₂ : (Fconj a b)^[2] (yr a) = yl a)
    (h₃ : (Fconj a b)^[3] (yl a) = yf a b) :
    ∃ s₀ C z₁ z₂ : ℝ, 0 < s₀ ∧ 0 < C ∧ yl a < z₁ ∧ z₁ < yr a ∧ z₁ ≠ yf a b ∧
      yl a < z₂ ∧ z₂ < yr a ∧ z₂ ≠ yf a b ∧
      ∀ s : ℝ, 0 < s → s ≤ s₀ →
        Icc (Fconj a b (yr a)) (Fconj a b (yl a)) ∩ Fconj a b ⁻¹' ball (Fconj a b (yr a)) s ⊆
            ball (yr a) (C * √s) ∧
        Icc (Fconj a b (yr a)) (Fconj a b (yl a)) ∩ Fconj a b ⁻¹' ball (yl a) s ⊆
            ball (Fconj a b (yr a)) (C * s) ∪ ball z₁ (C * s) ∧
        Icc (Fconj a b (yr a)) (Fconj a b (yl a)) ∩ Fconj a b ⁻¹' ball (Fconj a b (yl a)) s ⊆
            ball (yl a) (C * √s) ∧
        Icc (Fconj a b (yr a)) (Fconj a b (yl a)) ∩
            Fconj a b ⁻¹' ball (Fconj a b (Fconj a b (yl a))) s ⊆
            ball (Fconj a b (yl a)) (C * s) ∪ ball z₂ (C * s) ∧
        Icc (Fconj a b (yr a)) (Fconj a b (yl a)) ∩ Fconj a b ⁻¹' ball (yf a b) s ⊆
            ball (yf a b) (s / 2) ∪ ball (Fconj a b (Fconj a b (yl a))) (C * s) := by
  obtain ⟨hyl, hyr, h01, h1l, hlf, hf0, hr5, hFf, hm1, hm2, hm3, hK⟩ :=
    claim_5_3_2_core_facts a b ha₁ ha₂ hb₁ hb₂ h₂
  have ha : 4 < a := by linarith
  have ha0 : 0 < a := by linarith
  obtain ⟨hd0, hd1⟩ := dd_bounds a ha
  have hdl := dd_lower a ha₁
  have hyu := yr_upper a ha₁
  have hsq := dd_sq a ha
  have hFc := F_cont a b
  set F := Fconj a b with hF
  set p0 := F (yr a) with hp0
  set p5 := F (yl a) with hp5
  set p1 := F p5 with hp1
  have h2' : F p0 = yl a := h₂
  have h3' : F p1 = yf a b := h₃
  -- lower bound on b (from h₂)
  have hp0e : p0 = yr a + b - (1 / 2 + dd a) := by rw [hp0, hF, Fconj_eq, S_yr a ha]
  have hb_lo : (1 / 2 + dd a - 2 * yr a) / 2 ≤ b := by
    have := S_pos a p0
    have e := h2'
    rw [hF, Fconj_eq, hyl] at e
    linarith
  clear_value p1 p5 p0
  -- auxiliary preimages on the decreasing branch
  have hylr : yl a ≤ yr a := by linarith
  have hivt := intermediate_value_Icc' hylr hFc.continuousOn
  obtain ⟨z₁, hz1m, hz1⟩ := hivt (show yl a ∈ Icc (F (yr a)) (F (yl a)) from ⟨by linarith, by linarith⟩)
  obtain ⟨z₂, hz2m, hz2⟩ := hivt (show p1 ∈ Icc (F (yr a)) (F (yl a)) from ⟨by linarith, by linarith⟩)
  have hz1a : yl a < z₁ := lt_of_le_of_ne hz1m.1 (by rintro rfl; rw [← hp5] at hz1; linarith)
  have hz1b : z₁ < yr a := lt_of_le_of_ne hz1m.2 (by rintro rfl; rw [← hp0] at hz1; linarith)
  have hz1f : z₁ ≠ yf a b := by rintro rfl; rw [hFf] at hz1; linarith
  have hz2a : yl a < z₂ := lt_of_le_of_ne hz2m.1 (by rintro rfl; rw [← hp5] at hz2; linarith)
  have hz2b : z₂ < yr a := lt_of_le_of_ne hz2m.2 (by rintro rfl; rw [← hp0] at hz2; linarith)
  have hz2f : z₂ ≠ yf a b := by rintro rfl; rw [hFf] at hz2; linarith
  -- derivatives at the regular preimages
  have dp0 : 0 < D1 a p0 := D1_pos_left a p0 ha (by linarith)
  have dz1 : D1 a z₁ < 0 := D1_neg_mid a z₁ ha hz1a hz1b
  have dp5 : 0 < D1 a p5 := D1_pos_right a p5 ha hr5
  have dz2 : D1 a z₂ < 0 := D1_neg_mid a z₂ ha hz2a hz2b
  have dp1 : 0 < D1 a p1 := D1_pos_left a p1 ha h1l
  have dyf : D1 a (yf a b) ≤ -4 := by
    have hSf : S a (yf a b) = b := S_yf a b ha0 (by linarith) (by linarith)
    simp only [D1, hSf]
    have hb36 : (36 : ℝ) / 100 ≤ b := by linarith
    have h1 : (2304 : ℝ) / 10000 ≤ b * (1 - b) := by
      nlinarith [mul_nonneg (sub_nonneg.2 hb36) (show (0 : ℝ) ≤ 64 / 100 - b by linarith)]
    nlinarith
  obtain ⟨ra, hra, La⟩ := lin_bound F _ p0 (hasDerivAt_F' a b p0) dp0.ne'
  obtain ⟨rb, hrb, Lb⟩ := lin_bound F _ z₁ (hasDerivAt_F' a b z₁) dz1.ne
  obtain ⟨rc, hrc, Lc⟩ := lin_bound F _ p5 (hasDerivAt_F' a b p5) dp5.ne'
  obtain ⟨rd, hrd, Ld⟩ := lin_bound F _ z₂ (hasDerivAt_F' a b z₂) dz2.ne
  obtain ⟨re, hre, Le⟩ := lin_bound F _ p1 (hasDerivAt_F' a b p1) dp1.ne'
  obtain ⟨rf, hrf, Lf⟩ := lin_bound F _ (yf a b) (hasDerivAt_F' a b (yf a b)) (by linarith)
  -- quadratic bounds at the critical points
  have hSr : S a (yr a) * (1 - S a (yr a)) = 1 / a := by
    rw [S_yr a ha]; linear_combination -hsq
  have hSl : S a (yl a) * (1 - S a (yl a)) = 1 / a := by
    rw [S_yl a ha]; linear_combination -hsq
  have D1r : D1 a (yr a) = 0 := by simp only [D1, hSr]; field_simp; ring
  have D1l : D1 a (yl a) = 0 := by simp only [D1, hSl]; field_simp; ring
  have D2r : D2 a (yr a) = 2 * a * dd a := by
    simp only [D2]; rw [hSr, S_yr a ha]; field_simp; ring
  have D2l : D2 a (yl a) = -(2 * a * dd a) := by
    simp only [D2]; rw [hSl, S_yl a ha]; field_simp; ring
  have hk : 0 < 2 * a * dd a := by positivity
  obtain ⟨rr, hrr, Hr⟩ := Metric.continuousAt_iff.1 (D2_cont a).continuousAt (a * dd a) (by positivity)
  obtain ⟨rl, hrl, Hl⟩ := Metric.continuousAt_iff.1 (D2_cont a).continuousAt (a * dd a) (by positivity)
  have Qr := quad_bound F (D1 a) (D2 a) (yr a) rr (a * dd a / 2) (hasDerivAt_F' a b)
    (hasDerivAt_D1 a) D1r (fun t ht => by
      have := Hr (show dist t (yr a) < rr by rw [Real.dist_eq]; exact ht)
      rw [Real.dist_eq, D2r] at this
      have := (abs_lt.1 this).1
      linarith)
  have Ql := quad_bound (fun y => -F y) (fun y => -D1 a y) (fun y => -D2 a y) (yl a) rl
    (a * dd a / 2) (fun t => (hasDerivAt_F' a b t).neg) (fun t => (hasDerivAt_D1 a t).neg)
    (by simp [D1l]) (fun t ht => by
      have := Hl (show dist t (yl a) < rl by rw [Real.dist_eq]; exact ht)
      rw [Real.dist_eq, D2l] at this
      have := (abs_lt.1 this).2
      linarith)
  have hκ : 0 < a * dd a / 2 := by positivity
  -- monotonicity consequences on the core
  have hKs : ∀ x ∈ Icc p0 p5, x ≤ yl a → yl a ≤ F x := fun x hx h => by
    rw [← h2']; exact hm1.monotoneOn (Set.mem_Iic.2 (by linarith)) (Set.mem_Iic.2 h) hx.1
  have hKr : ∀ x ∈ Icc p0 p5, yr a ≤ x → F x ≤ p1 := fun x hx h =>
    hp1 ▸ hm3.monotoneOn (Set.mem_Ici.2 h) (Set.mem_Ici.2 hr5.le) hx.2
  have inj1 : ∀ x y, x ≤ yl a → y ≤ yl a → F x = F y → x = y := fun x y hx hy h =>
    hm1.injOn (Set.mem_Iic.2 hx) (Set.mem_Iic.2 hy) h
  have inj2 : ∀ x y, x ∈ Icc (yl a) (yr a) → y ∈ Icc (yl a) (yr a) → F x = F y → x = y :=
    fun x y hx hy h => hm2.injOn hx hy h
  have inj3 : ∀ x y, yr a ≤ x → yr a ≤ y → F x = F y → x = y := fun x y hx hy h =>
    hm3.injOn (Set.mem_Ici.2 hx) (Set.mem_Ici.2 hy) h
  have incl : ∀ (U : Set ℝ) (m s q : ℝ), (∀ x ∈ Icc p0 p5, x ∉ U → m ≤ |F x - q|) → s ≤ m →
      ∀ x ∈ Icc p0 p5, |F x - q| < s → x ∈ U := by
    intro U m s q hsep hs x hx hxs
    by_contra hxU
    have := hsep x hx hxU
    linarith
  -- the five separations
  obtain ⟨m0, hm0, S0⟩ := sep F hFc p0 p5 p0 (ball (yr a) rr) isOpen_ball (fun x hx he => by
    have : x = yr a := by
      rcases le_or_gt x (yl a) with h1 | h1
      · have := hKs x hx h1; linarith
      rcases le_or_gt x (yr a) with h2 | h2
      · exact inj2 x (yr a) ⟨h1.le, h2⟩ ⟨hylr, le_rfl⟩ (he.trans hp0)
      · exact inj3 x (yr a) h2.le le_rfl (he.trans hp0)
    rw [this]; exact mem_ball_self hrr)
  obtain ⟨m1, hm1', S1⟩ := sep F hFc p0 p5 (yl a) (ball p0 ra ∪ ball z₁ rb)
    (isOpen_ball.union isOpen_ball) (fun x hx he => by
      rcases le_or_gt x (yl a) with h1 | h1
      · left; rw [inj1 x p0 h1 (by linarith) (he.trans h2'.symm)]; exact mem_ball_self hra
      rcases le_or_gt x (yr a) with h2 | h2
      · right; rw [inj2 x z₁ ⟨h1.le, h2⟩ ⟨hz1a.le, hz1b.le⟩ (he.trans hz1.symm)]
        exact mem_ball_self hrb
      · have := hKr x hx h2.le; linarith)
  obtain ⟨m2, hm2', S2⟩ := sep F hFc p0 p5 p5 (ball (yl a) rl) isOpen_ball (fun x hx he => by
    have : x = yl a := by
      rcases le_or_gt x (yl a) with h1 | h1
      · exact inj1 x (yl a) h1 le_rfl (he.trans hp5)
      rcases le_or_gt x (yr a) with h2 | h2
      · exact inj2 x (yl a) ⟨h1.le, h2⟩ ⟨le_rfl, hylr⟩ (he.trans hp5)
      · have := hKr x hx h2.le; linarith
    rw [this]; exact mem_ball_self hrl)
  obtain ⟨m3, hm3', S3⟩ := sep F hFc p0 p5 p1 (ball p5 rc ∪ ball z₂ rd)
    (isOpen_ball.union isOpen_ball) (fun x hx he => by
      rcases le_or_gt x (yl a) with h1 | h1
      · have := hKs x hx h1; linarith
      rcases le_or_gt x (yr a) with h2 | h2
      · right; rw [inj2 x z₂ ⟨h1.le, h2⟩ ⟨hz2a.le, hz2b.le⟩ (he.trans hz2.symm)]
        exact mem_ball_self hrd
      · left; rw [inj3 x p5 h2.le hr5.le (he.trans hp1)]; exact mem_ball_self hrc)
  obtain ⟨m4, hm4', S4⟩ := sep F hFc p0 p5 (yf a b) (ball (yf a b) rf ∪ ball p1 re)
    (isOpen_ball.union isOpen_ball) (fun x hx he => by
      rcases le_or_gt x (yl a) with h1 | h1
      · right; rw [inj1 x p1 h1 h1l.le (he.trans h3'.symm)]; exact mem_ball_self hre
      rcases le_or_gt x (yr a) with h2 | h2
      · left; rw [inj2 x (yf a b) ⟨h1.le, h2⟩ ⟨hlf.le, by linarith⟩ (he.trans hFf.symm)]
        exact mem_ball_self hrf
      · have := hKr x hx h2.le; linarith)
  -- constants
  have cA : 0 < |D1 a p0| / 2 := half_pos (abs_pos.2 dp0.ne')
  have cB : 0 < |D1 a z₁| / 2 := half_pos (abs_pos.2 dz1.ne)
  have cC : 0 < |D1 a p5| / 2 := half_pos (abs_pos.2 dp5.ne')
  have cD : 0 < |D1 a z₂| / 2 := half_pos (abs_pos.2 dz2.ne)
  have cE : 0 < |D1 a p1| / 2 := half_pos (abs_pos.2 dp1.ne')
  have cF : 2 ≤ |D1 a (yf a b)| / 2 := by
    have h4 := neg_le_abs (D1 a (yf a b)); linarith only [h4, dyf]
  obtain ⟨C, hC⟩ : ∃ C : ℝ, C = 1 / √(a * dd a / 2) + 1 / (|D1 a p0| / 2) +
    1 / (|D1 a z₁| / 2) + 1 / (|D1 a p5| / 2) + 1 / (|D1 a z₂| / 2) + 1 / (|D1 a p1| / 2) :=
    ⟨_, rfl⟩
  have hsκ : 0 < 1 / √(a * dd a / 2) := div_pos one_pos (Real.sqrt_pos.2 hκ)
  have iA : 0 < 1 / (|D1 a p0| / 2) := div_pos one_pos cA
  have iB : 0 < 1 / (|D1 a z₁| / 2) := div_pos one_pos cB
  have iC : 0 < 1 / (|D1 a p5| / 2) := div_pos one_pos cC
  have iD : 0 < 1 / (|D1 a z₂| / 2) := div_pos one_pos cD
  have iE : 0 < 1 / (|D1 a p1| / 2) := div_pos one_pos cE
  have hC0 : 0 < C := by linarith only [hC, hsκ, iA, iB, iC, iD, iE]
  have Cκ : 1 / √(a * dd a / 2) ≤ C := by linarith only [hC, hsκ, iA, iB, iC, iD, iE]
  have CA : 1 / (|D1 a p0| / 2) ≤ C := by linarith only [hC, hsκ, iA, iB, iC, iD, iE]
  have CB : 1 / (|D1 a z₁| / 2) ≤ C := by linarith only [hC, hsκ, iA, iB, iC, iD, iE]
  have CC : 1 / (|D1 a p5| / 2) ≤ C := by linarith only [hC, hsκ, iA, iB, iC, iD, iE]
  have CD : 1 / (|D1 a z₂| / 2) ≤ C := by linarith only [hC, hsκ, iA, iB, iC, iD, iE]
  have CE : 1 / (|D1 a p1| / 2) ≤ C := by linarith only [hC, hsκ, iA, iB, iC, iD, iE]
  refine ⟨min (min m0 m1) (min m2 (min m3 m4)), C, z₁, z₂, by positivity, hC0, hz1a, hz1b, hz1f,
    hz2a, hz2b, hz2f, fun s hs hss => ?_⟩
  have hs0 : s ≤ m0 := hss.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hs1 : s ≤ m1 := hss.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hs2 : s ≤ m2 := hss.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hs3 : s ≤ m3 := hss.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hs4 : s ≤ m4 := hss.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rintro x ⟨hx, hxb⟩
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hxb
    have hU := incl _ _ _ _ S0 hs0 x hx hxb
    rw [Metric.mem_ball, Real.dist_eq] at hU ⊢
    have := Qr x hU
    rw [← hp0] at this
    exact quad_to_ball _ _ _ _ hκ (lt_of_le_of_lt this (lt_of_le_of_lt (le_abs_self _) hxb)) Cκ
  · rintro x ⟨hx, hxb⟩
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hxb
    rcases incl _ _ _ _ S1 hs1 x hx hxb with hU | hU
    · left
      rw [Metric.mem_ball, Real.dist_eq] at hU ⊢
      have := La x hU
      rw [h2'] at this
      exact lin_to_ball _ _ _ _ cA (lt_of_le_of_lt this hxb) CA
    · right
      rw [Metric.mem_ball, Real.dist_eq] at hU ⊢
      have := Lb x hU
      rw [hz1] at this
      exact lin_to_ball _ _ _ _ cB (lt_of_le_of_lt this hxb) CB
  · rintro x ⟨hx, hxb⟩
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hxb
    have hU := incl _ _ _ _ S2 hs2 x hx hxb
    rw [Metric.mem_ball, Real.dist_eq] at hU ⊢
    have := Ql x hU
    have e : -F x - -F (yl a) = -(F x - p5) := by rw [hp5]; ring
    rw [e] at this
    exact quad_to_ball _ _ _ _ hκ (lt_of_le_of_lt (this.trans (neg_le_abs _)) hxb) Cκ
  · rintro x ⟨hx, hxb⟩
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hxb
    rcases incl _ _ _ _ S3 hs3 x hx hxb with hU | hU
    · left
      rw [Metric.mem_ball, Real.dist_eq] at hU ⊢
      have := Lc x hU
      rw [← hp1] at this
      exact lin_to_ball _ _ _ _ cC (lt_of_le_of_lt this hxb) CC
    · right
      rw [Metric.mem_ball, Real.dist_eq] at hU ⊢
      have := Ld x hU
      rw [hz2] at this
      exact lin_to_ball _ _ _ _ cD (lt_of_le_of_lt this hxb) CD
  · rintro x ⟨hx, hxb⟩
    rw [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hxb
    rcases incl _ _ _ _ S4 hs4 x hx hxb with hU | hU
    · left
      rw [Metric.mem_ball, Real.dist_eq] at hU ⊢
      have := Lf x hU
      rw [hFf] at this
      have h2 : 2 * |x - yf a b| ≤ |F x - yf a b| :=
        (mul_le_mul_of_nonneg_right cF (abs_nonneg _)).trans this
      linarith only [h2, hxb]
    · right
      rw [Metric.mem_ball, Real.dist_eq] at hU ⊢
      have := Le x hU
      rw [h3'] at this
      exact lin_to_ball _ _ _ _ cE (lt_of_le_of_lt this hxb) CE
