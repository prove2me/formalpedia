-- Prove2me | solution 1 for PeskirShiryaev.LocalTime.LT.taylor_sum_above
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T02:48:16.242989+00:00
-- url     : https://prove2.me/submissions/db7bde45-7483-4899-be65-b8f3cf154d68

import Definitions.hex_19.hex_8c.Def_PeskirShiryaev_LocalTime_LTBasic

section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology

namespace PeskirShiryaev.LocalTime.LT.TAux

lemma mvt_bound {f f' : ℝ → ℝ} {x y C : ℝ} (hcont : ContinuousOn f (Set.uIcc x y))
    (hd : ∀ u, min x y < u → u < max x y → HasDerivAt f (f' u) u)
    (hC : ∀ u, min x y < u → u < max x y → |f' u| ≤ C) : |f y - f x| ≤ C * |y - x| := by
  rcases lt_trichotomy x y with hxy | hxy | hxy
  · rw [Set.uIcc_of_le hxy.le] at hcont
    obtain ⟨u, hu, hu'⟩ := exists_hasDerivAt_eq_slope f f' hxy hcont
      (fun u hu => hd u (by rw [min_eq_left hxy.le]; exact hu.1)
        (by rw [max_eq_right hxy.le]; exact hu.2))
    have hb := hC u (by rw [min_eq_left hxy.le]; exact hu.1)
        (by rw [max_eq_right hxy.le]; exact hu.2)
    have hpos : 0 < y - x := sub_pos.mpr hxy
    have : f y - f x = f' u * (y - x) := by rw [hu']; field_simp
    rw [this, abs_mul]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)
  · subst hxy; simp
  · rw [Set.uIcc_of_ge hxy.le] at hcont
    obtain ⟨u, hu, hu'⟩ := exists_hasDerivAt_eq_slope f f' hxy hcont
      (fun u hu => hd u (by rw [min_eq_right hxy.le]; exact hu.1)
        (by rw [max_eq_left hxy.le]; exact hu.2))
    have hb := hC u (by rw [min_eq_right hxy.le]; exact hu.1)
        (by rw [max_eq_left hxy.le]; exact hu.2)
    have hpos : 0 < x - y := sub_pos.mpr hxy
    have : f x - f y = f' u * (x - y) := by rw [hu']; field_simp
    rw [abs_sub_comm, this, abs_sub_comm y x, abs_mul]
    exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)

lemma btw_dist {x y v p : ℝ} (h1 : min x y ≤ v) (h2 : v ≤ max x y) :
    |v - p| ≤ max |x - p| |y - p| := by
  rcases le_total x y with hxy | hxy
  · rw [min_eq_left hxy] at h1; rw [max_eq_right hxy] at h2
    rcases le_total v p with hvp | hvp
    · exact le_max_of_le_left (by rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith)
    · exact le_max_of_le_right (by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith)
  · rw [min_eq_right hxy] at h1; rw [max_eq_left hxy] at h2
    rcases le_total v p with hvp | hvp
    · exact le_max_of_le_right (by rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]; linarith)
    · exact le_max_of_le_left (by rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]; linarith)

lemma btw_abs {x y v B : ℝ} (hx : |x| ≤ B) (hy : |y| ≤ B) (h1 : min x y ≤ v) (h2 : v ≤ max x y) :
    |v| ≤ B := by
  have := btw_dist (p := 0) h1 h2
  simp only [sub_zero] at this
  exact this.trans (max_le hx hy)

variable {c : ℝ≥0 → ℝ} {F Ft Fx Fxx : ℝ≥0 → ℝ → ℝ}

lemma step (hF : C12Above c F Ft Fx Fxx) {t : ℝ≥0} {B ε δ C2 : ℝ}
    (hmod : ∀ s₁ s₂ : ℝ≥0, ∀ u₁ u₂ : ℝ, s₁ ≤ t → s₂ ≤ t → |u₁| ≤ B + 1 → |u₂| ≤ B + 1 →
      dist s₁ s₂ < δ → |u₁ - u₂| < δ →
      |Ft s₁ u₁ - Ft s₂ u₂| ≤ ε ∧ |Fx s₁ u₁ - Fx s₂ u₂| ≤ ε ∧ |Fxx s₁ u₁ - Fxx s₂ u₂| ≤ ε)
    (hC2 : ∀ s u, s ≤ t → |u| ≤ B + 1 → |Fxx s u| ≤ C2)
    {a b : ℝ≥0} (hab : a ≤ b) (hbt : b ≤ t) {za zb m : ℝ}
    (hca : c a ≤ za) (hcb : c b ≤ zb) (hm : ∀ s, a ≤ s → s ≤ b → c s ≤ m)
    (hza : |za| ≤ B) (hzb : |zb| ≤ B) (hmB : |m| ≤ B)
    (hdt : (b : ℝ) - a < δ) (hd : |zb - za| < δ) (hw : |max zb m - za| < δ) :
    |F b zb - F a za - Ft a za * ((b : ℝ) - a) - Fx a za * (zb - za)
        - (1 / 2 : ℝ) * Fxx a za * (zb - za) ^ 2|
      ≤ C2 / 2 * (max zb m - zb) ^ 2 + C2 * (max zb m - zb) * |zb - za| +
        ε * (max zb m - zb) + ε * ((b : ℝ) - a) + 2 * ε * (max zb m - zb) ^ 2 +
        2 * ε * (zb - za) ^ 2 := by
  obtain ⟨hFc, hFtc, hFxc, hFxxc, hdtF, hdxF, hdxxF⟩ := hF
  set w := max zb m with hwdef
  have hδ : 0 < δ := lt_of_le_of_lt (abs_nonneg _) hd
  have hwB : |w| ≤ B := abs_le.mpr ⟨le_trans (abs_le.mp hzb).1 (le_max_left _ _),
    max_le (abs_le.mp hzb).2 (abs_le.mp hmB).2⟩
  have hcaw : c a ≤ w := (hm a le_rfl hab).trans (le_max_right _ _)
  have hzbw : zb ≤ w := le_max_left _ _
  have hat : a ≤ t := hab.trans hbt
  have hB1 : ∀ x : ℝ, |x| ≤ B → |x| ≤ B + 1 := fun x hx => by linarith
  have hFu : ∀ s, Continuous (F s) := fun s => hFc.comp (continuous_const.prodMk continuous_id)
  have hFxu : ∀ s, Continuous (Fx s) := fun s => hFxc.comp (continuous_const.prodMk continuous_id)
  have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
  have hdist_ab : dist b a < δ := by
    rw [NNReal.dist_eq, abs_of_nonneg (by linarith)]; exact hdt
  have hdist_aa : dist a a < δ := by rw [dist_self]; exact hδ
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _)
    (hmod a a za za hat hat (hB1 _ hza) (hB1 _ hza) hdist_aa (by simpa using hδ)).1

  have hψ : ∀ u, min za w ≤ u → u ≤ max za w →
      |Fx a u - Fx a za - Fxx a za * (u - za)| ≤ ε * |u - za| := by
    intro u hu1 hu2
    have hmin : c a ≤ min za u := le_min hca (le_trans (le_min hca hcaw) hu1)
    have key := mvt_bound (f := fun v => Fx a v - Fxx a za * v)
      (f' := fun v => Fxx a v - Fxx a za) (x := za) (y := u) (C := ε)
      ((hFxu a).sub (continuous_const.mul continuous_id)).continuousOn
      (fun v hv1 hv2 => by
        have := (hdxxF a v (lt_of_le_of_lt hmin hv1)).sub ((hasDerivAt_id v).const_mul (Fxx a za))
        exact this.congr_deriv (by ring))
      (fun v hv1 hv2 => by
        have hvb : min za w ≤ v ∧ v ≤ max za w := by
          constructor
          · exact le_trans (le_min (min_le_left _ _) hu1) hv1.le
          · exact le_trans hv2.le (max_le (le_max_left _ _) hu2)
        have hvB : |v| ≤ B := btw_abs hza hwB hvb.1 hvb.2
        have hv' : |v - za| < δ := by
          have h1 := btw_dist (p := za) hvb.1 hvb.2
          simp only [sub_self, abs_zero] at h1
          exact lt_of_le_of_lt (h1.trans (max_le (abs_nonneg _) le_rfl)) hw
        exact (hmod a a v za hat hat (hB1 _ hvB) (hB1 _ hza) hdist_aa hv').2.2)
    have e : Fx a u - Fxx a za * u - (Fx a za - Fxx a za * za) =
        Fx a u - Fx a za - Fxx a za * (u - za) := by ring
    simpa only [e] using key
  have hA : |F a w - F a za - Fx a za * (w - za) - 1 / 2 * Fxx a za * (w - za) ^ 2| ≤
      ε * (w - za) ^ 2 := by
    have hmin : c a ≤ min za w := le_min hca hcaw
    have key := mvt_bound (f := fun u => F a u - Fx a za * u - 1 / 2 * Fxx a za * ((u - za) * (u - za)))
      (f' := fun u => Fx a u - Fx a za - Fxx a za * (u - za)) (x := za) (y := w)
      (C := ε * |w - za|)
      (by
        apply Continuous.continuousOn
        exact ((hFu a).sub (continuous_const.mul continuous_id)).sub
          (continuous_const.mul ((continuous_id.sub continuous_const).mul
            (continuous_id.sub continuous_const))))
      (fun u hu1 hu2 => by
        have h1 := hdxF a u (lt_of_le_of_lt hmin hu1)
        have h2 : HasDerivAt (fun u => Fx a za * u) (Fx a za) u := by
          simpa using (hasDerivAt_id u).const_mul (Fx a za)
        have h3 : HasDerivAt (fun u => 1 / 2 * Fxx a za * ((u - za) * (u - za)))
            (Fxx a za * (u - za)) u := by
          have := (((hasDerivAt_id u).sub_const za).mul ((hasDerivAt_id u).sub_const za)).const_mul
            (1 / 2 * Fxx a za)
          exact this.congr_deriv (by simp only [id]; ring)
        exact (h1.sub h2).sub h3)
      (fun u hu1 hu2 => by
        have := hψ u hu1.le hu2.le
        refine this.trans (mul_le_mul_of_nonneg_left ?_ hε0)
        have h1 := btw_dist (p := za) hu1.le hu2.le
        simp only [sub_self, abs_zero] at h1
        exact h1.trans (max_le (abs_nonneg _) le_rfl))
    have e : (F a w - Fx a za * w - 1 / 2 * Fxx a za * ((w - za) * (w - za))) -
        (F a za - Fx a za * za - 1 / 2 * Fxx a za * ((za - za) * (za - za))) =
        F a w - F a za - Fx a za * (w - za) - 1 / 2 * Fxx a za * (w - za) ^ 2 := by ring
    rw [e] at key
    calc _ ≤ ε * |w - za| * |w - za| := key
      _ = ε * (w - za) ^ 2 := by rw [mul_assoc, abs_mul_abs_self, sq]

  have hBv : |F b w - F b zb - Fx a za * (w - zb)| ≤ ε * (w - zb) := by
    have key := mvt_bound (f := fun u => F b u - Fx a za * u)
      (f' := fun u => Fx b u - Fx a za) (x := zb) (y := w) (C := ε)
      (((hFu b).sub (continuous_const.mul continuous_id)).continuousOn)
      (fun u hu1 hu2 => by
        rw [min_eq_left hzbw] at hu1
        have := (hdxF b u (lt_of_le_of_lt hcb hu1)).sub ((hasDerivAt_id u).const_mul (Fx a za))
        exact this.congr_deriv (by simp))
      (fun u hu1 hu2 => by
        have huB : |u| ≤ B := btw_abs hzb hwB hu1.le hu2.le
        have hu' : |u - za| < δ :=
          lt_of_le_of_lt (btw_dist (p := za) hu1.le hu2.le) (max_lt hd hw)
        exact (hmod b a u za hbt hat (hB1 _ huB) (hB1 _ hza) hdist_ab hu').2.1)
    have e : F b w - Fx a za * w - (F b zb - Fx a za * zb) =
        F b w - F b zb - Fx a za * (w - zb) := by ring
    rw [e, abs_of_nonneg (sub_nonneg.mpr hzbw)] at key
    exact key

  have hMx : ∀ x, w < x → x ≤ w + 1 → |x - za| < δ →
      |F b x - F a x - Ft a za * ((b : ℝ) - a)| ≤ ε * ((b : ℝ) - a) := by
    intro x hx1 hx2 hx3
    have hxB : |x| ≤ B + 1 := by
      rw [abs_le] at hwB ⊢; constructor <;> linarith
    have key := mvt_bound (f := fun r : ℝ => F r.toNNReal x - Ft a za * r)
      (f' := fun r => Ft r.toNNReal x - Ft a za) (x := (a : ℝ)) (y := (b : ℝ)) (C := ε)
      (by
        apply Continuous.continuousOn
        exact (hFc.comp (continuous_real_toNNReal.prodMk continuous_const)).sub
          (continuous_const.mul continuous_id))
      (fun r hr1 hr2 => by
        rw [min_eq_left hab'] at hr1; rw [max_eq_right hab'] at hr2
        have hr0 : 0 < r := lt_of_le_of_lt a.coe_nonneg hr1
        have hra : a ≤ r.toNNReal := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0.le]; exact hr1.le
        have hrb : r.toNNReal ≤ b := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0.le]; exact hr2.le
        have hc' : c r.toNNReal < x :=
          lt_of_le_of_lt ((hm _ hra hrb).trans (le_max_right _ _)) hx1
        have h1 := hdtF r.toNNReal x hc'
        rw [Real.coe_toNNReal _ hr0.le] at h1
        have h2 := h1.hasDerivAt (Ici_mem_nhds hr0)
        have := h2.sub ((hasDerivAt_id r).const_mul (Ft a za))
        exact this.congr_deriv (by simp))
      (fun r hr1 hr2 => by
        rw [min_eq_left hab'] at hr1; rw [max_eq_right hab'] at hr2
        have hr0 : 0 < r := lt_of_le_of_lt a.coe_nonneg hr1
        have hrt : r.toNNReal ≤ t := by
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hr0.le]
          exact hr2.le.trans (by exact_mod_cast hbt)
        have hrd : dist r.toNNReal a < δ := by
          rw [NNReal.dist_eq, Real.coe_toNNReal _ hr0.le, abs_of_nonneg (by linarith)]
          linarith
        exact (hmod r.toNNReal a x za hrt hat hxB (hB1 _ hza) hrd hx3).1)
    have e : F (b : ℝ).toNNReal x - Ft a za * b - (F (a : ℝ).toNNReal x - Ft a za * a) =
        F b x - F a x - Ft a za * ((b : ℝ) - a) := by
      simp only [Real.toNNReal_coe]; ring
    rw [e, abs_of_nonneg (show (0:ℝ) ≤ (b : ℝ) - a by linarith)] at key
    exact key
  have hM : |F b w - F a w - Ft a za * ((b : ℝ) - a)| ≤ ε * ((b : ℝ) - a) := by
    have hη0 : 0 < min 1 (δ - |w - za|) := lt_min one_pos (by linarith)
    have hcont : Continuous (fun x => |F b x - F a x - Ft a za * ((b : ℝ) - a)|) :=
      (((hFu b).sub (hFu a)).sub continuous_const).abs
    refine le_of_tendsto ((hcont.tendsto w).mono_left (nhdsWithin_le_nhds (s := Set.Ioi w))) ?_
    filter_upwards [Ioo_mem_nhdsGT (show w < w + min 1 (δ - |w - za|) by linarith)] with x hx
    have h1 := min_le_left 1 (δ - |w - za|)
    have h2 := min_le_right 1 (δ - |w - za|)
    refine hMx x hx.1 (by linarith [hx.2]) ?_
    have := abs_sub_le x w za
    rw [abs_of_pos (sub_pos.mpr hx.1)] at this
    linarith [hx.2]

  have hq : |Fxx a za| ≤ C2 := hC2 a za hat (hB1 _ hza)
  have ho : 0 ≤ w - zb := sub_nonneg.mpr hzbw
  have hE : F b zb - F a za - Ft a za * ((b : ℝ) - a) - Fx a za * (zb - za)
        - (1 / 2 : ℝ) * Fxx a za * (zb - za) ^ 2 =
      -(F b w - F b zb - Fx a za * (w - zb)) + (F b w - F a w - Ft a za * ((b : ℝ) - a)) +
      (F a w - F a za - Fx a za * (w - za) - 1 / 2 * Fxx a za * (w - za) ^ 2) +
      (1 / 2 * Fxx a za * (w - zb) ^ 2 + Fxx a za * (w - zb) * (zb - za)) := by ring
  have h1 : |1 / 2 * Fxx a za * (w - zb) ^ 2| ≤ C2 / 2 * (w - zb) ^ 2 := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 1 / 2), abs_of_nonneg (sq_nonneg (w - zb))]
    nlinarith [sq_nonneg (w - zb)]
  have h2 : |Fxx a za * (w - zb) * (zb - za)| ≤ C2 * (w - zb) * |zb - za| := by
    rw [abs_mul, abs_mul, abs_of_nonneg ho]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hq ho) (abs_nonneg _)
  have h3 : ε * (w - za) ^ 2 ≤ 2 * ε * (w - zb) ^ 2 + 2 * ε * (zb - za) ^ 2 := by
    have : (w - za) ^ 2 ≤ 2 * (w - zb) ^ 2 + 2 * (zb - za) ^ 2 := by
      have e2 : 2 * (w - zb) ^ 2 + 2 * (zb - za) ^ 2 - (w - za) ^ 2 = (w - zb - (zb - za)) ^ 2 := by
        ring
      linarith [sq_nonneg (w - zb - (zb - za))]
    have := mul_le_mul_of_nonneg_left this hε0
    linarith
  rw [hE]
  generalize F b w - F b zb - Fx a za * (w - zb) = X1 at hBv ⊢
  generalize F b w - F a w - Ft a za * ((b : ℝ) - a) = X2 at hM ⊢
  generalize F a w - F a za - Fx a za * (w - za) - 1 / 2 * Fxx a za * (w - za) ^ 2 = X3 at hA ⊢
  generalize 1 / 2 * Fxx a za * (w - zb) ^ 2 = X4 at h1 ⊢
  generalize Fxx a za * (w - zb) * (zb - za) = X5 at h2 ⊢
  calc |-X1 + X2 + X3 + (X4 + X5)| ≤ |X1| + |X2| + |X3| + (|X4| + |X5|) := by
        have := abs_add_le (-X1 + X2 + X3) (X4 + X5)
        have := abs_add_le (-X1 + X2) X3
        have := abs_add_le (-X1) X2
        have := abs_add_le X4 X5
        rw [abs_neg] at *
        linarith
    _ ≤ _ := by linarith

lemma gp_mono_succ (n : ℕ) (t : ℝ≥0) (k : ℕ) : gp n t k ≤ gp n t (k + 1) := by
  unfold gp
  apply min_le_min_right
  gcongr
  exact_mod_cast Nat.le_succ k

lemma gp_le (n : ℕ) (t : ℝ≥0) (k : ℕ) : gp n t k ≤ t := min_le_right _ _

lemma gp_zero (n : ℕ) (t : ℝ≥0) : gp n t 0 = 0 := by simp [gp]

lemma gp_coe (n : ℕ) (t : ℝ≥0) (k : ℕ) : (gp n t k : ℝ) = min ((k : ℝ) / 2 ^ n) (t : ℝ) := by
  simp [gp]

lemma gp_step (n : ℕ) (t : ℝ≥0) (k : ℕ) :
    (gp n t (k + 1) : ℝ) - gp n t k ≤ (1 / 2 : ℝ) ^ n := by
  rw [gp_coe, gp_coe]
  have e : ((k + 1 : ℕ) : ℝ) / 2 ^ n = (k : ℝ) / 2 ^ n + (1 / 2 : ℝ) ^ n := by
    push_cast; rw [one_div_pow]; ring
  rw [e]
  have h1 : min ((k : ℝ) / 2 ^ n + (1 / 2 : ℝ) ^ n) (t : ℝ) ≤
      min ((k : ℝ) / 2 ^ n + (1 / 2 : ℝ) ^ n) ((t : ℝ) + (1 / 2 : ℝ) ^ n) :=
    min_le_min le_rfl (by have : (0:ℝ) ≤ (1 / 2 : ℝ) ^ n := by positivity
                          linarith)
  rw [min_add_add_right] at h1
  linarith

lemma evar_sum (f : ℝ≥0 → ℝ) (p : ℕ → ℝ≥0) (hp : ∀ k, p k ≤ p (k + 1)) (N : ℕ) :
    ∑ k ∈ Finset.range N, eVariationOn f (Set.Icc (p k) (p (k + 1))) =
      eVariationOn f (Set.Icc (p 0) (p N)) := by
  induction N with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, Set.Icc_self]
    exact (eVariationOn.subsingleton f Set.subsingleton_singleton).symm
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    have hmono : p 0 ≤ p N := monotone_nat_of_le_succ hp (Nat.zero_le N)
    have := eVariationOn.Icc_add_Icc f (s := Set.univ) hmono (hp N) (Set.mem_univ _)
    simpa only [Set.univ_inter] using this

end PeskirShiryaev.LocalTime.LT.TAux

namespace PeskirShiryaev.LocalTime.LT

open TAux in
theorem taylor_sum_above_pf {c : ℝ≥0 → ℝ} (hc : RegularCurve c) {F Ft Fx Fxx : ℝ≥0 → ℝ → ℝ}
    (hF : C12Above c F Ft Fx Fxx) {z : ℝ≥0 → ℝ} (hz : Continuous z) (hzc : ∀ t, c t ≤ z t)
    (t : ℝ≥0) :
    ∀ η > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      |∑ k ∈ Finset.range (gN n t),
          (F (gp n t (k + 1)) (z (gp n t (k + 1))) - F (gp n t k) (z (gp n t k))
            - Ft (gp n t k) (z (gp n t k)) * ((gp n t (k + 1) : ℝ) - gp n t k)
            - Fx (gp n t k) (z (gp n t k)) * (z (gp n t (k + 1)) - z (gp n t k))
            - (1 / 2 : ℝ) * Fxx (gp n t k) (z (gp n t k)) *
                (z (gp n t (k + 1)) - z (gp n t k)) ^ 2)|
        ≤ η * (1 + ∑ k ∈ Finset.range (gN n t), (z (gp n t (k + 1)) - z (gp n t k)) ^ 2) := by
  intro η hη
  obtain ⟨hcc, hcbv⟩ := hc
  have hF' := hF
  obtain ⟨hFc, hFtc, hFxc, hFxxc, -, -, -⟩ := hF'
  have hK0 : IsCompact (Set.Icc (0 : ℝ≥0) t) := isCompact_Icc
  obtain ⟨Bz, hBz⟩ := hK0.exists_bound_of_continuousOn hz.continuousOn
  obtain ⟨Bc, hBc⟩ := hK0.exists_bound_of_continuousOn hcc.continuousOn
  set B := max Bz Bc with hBdef
  have hzB : ∀ s, s ≤ t → |z s| ≤ B := fun s hs => by
    have := hBz s ⟨bot_le, hs⟩; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  have hcB : ∀ s, s ≤ t → |c s| ≤ B := fun s hs => by
    have := hBc s ⟨bot_le, hs⟩; rw [Real.norm_eq_abs] at this; exact this.trans (le_max_right _ _)
  have hK : IsCompact (Set.Icc (0 : ℝ≥0) t ×ˢ Set.Icc (-(B + 1)) (B + 1)) :=
    hK0.prod isCompact_Icc
  obtain ⟨C2₀, hC2₀⟩ := hK.exists_bound_of_continuousOn hFxxc.continuousOn
  set C2 := max C2₀ 0 with hC2def
  have hC20 : 0 ≤ C2 := le_max_right _ _
  have hC2 : ∀ s u, s ≤ t → |u| ≤ B + 1 → |Fxx s u| ≤ C2 := fun s u hs hu => by
    have := hC2₀ (s, u) ⟨⟨bot_le, hs⟩, abs_le.mp hu⟩
    rw [Real.norm_eq_abs] at this; exact this.trans (le_max_left _ _)
  have hVfin : eVariationOn c (Set.Icc 0 t) ≠ ⊤ := hcbv t
  set V := (eVariationOn c (Set.Icc 0 t)).toReal with hVdef
  have hV0 : 0 ≤ V := ENNReal.toReal_nonneg
  set ε := η / (2 * (3 * V + t + 1)) with hεdef
  have hden : 0 < 2 * (3 * V + (t : ℝ) + 1) := by positivity
  have hε : 0 < ε := div_pos hη hden
  have hεeq : ε * (2 * (3 * V + t + 1)) = η := by
    rw [hεdef]; field_simp
  have huc : ∀ G : ℝ≥0 → ℝ → ℝ, Continuous (fun p : ℝ≥0 × ℝ => G p.1 p.2) →
      ∃ δ > 0, ∀ s₁ s₂ : ℝ≥0, ∀ u₁ u₂ : ℝ, s₁ ≤ t → s₂ ≤ t → |u₁| ≤ B + 1 → |u₂| ≤ B + 1 →
        dist s₁ s₂ < δ → |u₁ - u₂| < δ → |G s₁ u₁ - G s₂ u₂| ≤ ε := by
    intro G hG
    obtain ⟨δ, hδ, h⟩ := Metric.uniformContinuousOn_iff.mp
      (hK.uniformContinuousOn_of_continuous hG.continuousOn) ε hε
    refine ⟨δ, hδ, fun s₁ s₂ u₁ u₂ h1 h2 h3 h4 h5 h6 => ?_⟩
    have := h (s₁, u₁) ⟨⟨bot_le, h1⟩, abs_le.mp h3⟩ (s₂, u₂) ⟨⟨bot_le, h2⟩, abs_le.mp h4⟩
      (by rw [Prod.dist_eq]; exact max_lt h5 (by rw [Real.dist_eq]; exact h6))
    rw [Real.dist_eq] at this
    exact this.le
  obtain ⟨δ1, hδ1, h1⟩ := huc Ft hFtc
  obtain ⟨δ2, hδ2, h2⟩ := huc Fx hFxc
  obtain ⟨δ3, hδ3, h3⟩ := huc Fxx hFxxc
  set δ := min δ1 (min δ2 δ3) with hδdef
  have hδ : 0 < δ := lt_min hδ1 (lt_min hδ2 hδ3)
  have hmod : ∀ s₁ s₂ : ℝ≥0, ∀ u₁ u₂ : ℝ, s₁ ≤ t → s₂ ≤ t → |u₁| ≤ B + 1 → |u₂| ≤ B + 1 →
      dist s₁ s₂ < δ → |u₁ - u₂| < δ →
      |Ft s₁ u₁ - Ft s₂ u₂| ≤ ε ∧ |Fx s₁ u₁ - Fx s₂ u₂| ≤ ε ∧ |Fxx s₁ u₁ - Fxx s₂ u₂| ≤ ε := by
    intro s₁ s₂ u₁ u₂ a1 a2 a3 a4 a5 a6
    have e1 : δ ≤ δ1 := min_le_left _ _
    have e2 : δ ≤ δ2 := (min_le_right _ _).trans (min_le_left _ _)
    have e3 : δ ≤ δ3 := (min_le_right _ _).trans (min_le_right _ _)
    exact ⟨h1 _ _ _ _ a1 a2 a3 a4 (a5.trans_le e1) (a6.trans_le e1),
      h2 _ _ _ _ a1 a2 a3 a4 (a5.trans_le e2) (a6.trans_le e2),
      h3 _ _ _ _ a1 a2 a3 a4 (a5.trans_le e3) (a6.trans_le e3)⟩
  set ρ := min (min 1 (δ / 3)) (η / (3 * (C2 * V + 1))) with hρdef
  have hCV : 0 < 3 * (C2 * V + 1) := by positivity
  have hρ : 0 < ρ := lt_min (lt_min one_pos (by linarith)) (div_pos hη hCV)
  have hρ1 : ρ ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hρδ : ρ ≤ δ / 3 := (min_le_left _ _).trans (min_le_right _ _)
  have hρη : ρ * (3 * (C2 * V + 1)) ≤ η := by
    have := mul_le_mul_of_nonneg_right (min_le_right (min 1 (δ / 3)) (η / (3 * (C2 * V + 1))))
      hCV.le
    rw [div_mul_cancel₀ _ hCV.ne'] at this
    exact this
  have huc1 : ∀ f : ℝ≥0 → ℝ, Continuous f →
      ∃ δ' > 0, ∀ s₁ s₂ : ℝ≥0, s₁ ≤ t → s₂ ≤ t → dist s₁ s₂ < δ' → |f s₁ - f s₂| ≤ ρ := by
    intro f hf
    obtain ⟨δ', hδ', h⟩ := Metric.uniformContinuousOn_iff.mp
      (hK0.uniformContinuousOn_of_continuous hf.continuousOn) ρ hρ
    refine ⟨δ', hδ', fun s₁ s₂ a1 a2 a3 => ?_⟩
    have := h s₁ ⟨bot_le, a1⟩ s₂ ⟨bot_le, a2⟩ a3
    rw [Real.dist_eq] at this
    exact this.le
  obtain ⟨δz, hδz, hucz⟩ := huc1 z hz
  obtain ⟨δc, hδc, hucc⟩ := huc1 c hcc
  set δ0 := min δ (min δz δc) with hδ0def
  have hδ0 : 0 < δ0 := lt_min hδ (lt_min hδz hδc)
  obtain ⟨n₀, hn₀⟩ := exists_pow_lt_of_lt_one hδ0 (by norm_num : (1 / 2 : ℝ) < 1)
  refine ⟨n₀, fun n hn => ?_⟩
  have hmesh : (1 / 2 : ℝ) ^ n < δ0 :=
    lt_of_le_of_lt (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn) hn₀
  have hm1 : (1 / 2 : ℝ) ^ n < δ := hmesh.trans_le (min_le_left _ _)
  have hm2 : (1 / 2 : ℝ) ^ n < δz := hmesh.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hm3 : (1 / 2 : ℝ) ^ n < δc := hmesh.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  have hS : ∀ k, ∃ s, gp n t k ≤ s ∧ s ≤ gp n t (k + 1) ∧
      ∀ r, gp n t k ≤ r → r ≤ gp n t (k + 1) → c r ≤ c s := by
    intro k
    obtain ⟨s, hs, hmax⟩ := (isCompact_Icc : IsCompact (Set.Icc (gp n t k) (gp n t (k + 1)))).exists_isMaxOn
      (Set.nonempty_Icc.mpr (gp_mono_succ n t k)) hcc.continuousOn
    exact ⟨s, hs.1, hs.2, fun r a1 a2 => hmax ⟨a1, a2⟩⟩
  choose S hS1 hS2 hS3 using hS

  have hEk : ∀ k, |F (gp n t (k + 1)) (z (gp n t (k + 1))) - F (gp n t k) (z (gp n t k))
            - Ft (gp n t k) (z (gp n t k)) * ((gp n t (k + 1) : ℝ) - gp n t k)
            - Fx (gp n t k) (z (gp n t k)) * (z (gp n t (k + 1)) - z (gp n t k))
            - (1 / 2 : ℝ) * Fxx (gp n t k) (z (gp n t k)) *
                (z (gp n t (k + 1)) - z (gp n t k)) ^ 2| ≤
        (3 / 2 * C2 * ρ + 3 * ε) * (eVariationOn c (Set.Icc (gp n t k) (gp n t (k + 1)))).toReal
          + ε * ((gp n t (k + 1) : ℝ) - gp n t k)
          + 2 * ε * (z (gp n t (k + 1)) - z (gp n t k)) ^ 2 := by
    intro k
    set a := gp n t k with ha
    set b := gp n t (k + 1) with hb
    set v := (eVariationOn c (Set.Icc a b)).toReal with hv
    have hab : a ≤ b := gp_mono_succ n t k
    have hbt : b ≤ t := gp_le n t (k + 1)
    have hat : a ≤ t := gp_le n t k
    have hab' : (a : ℝ) ≤ b := by exact_mod_cast hab
    have hΔ : (b : ℝ) - a ≤ (1 / 2 : ℝ) ^ n := gp_step n t k
    have hdab : dist a b < δz := by
      rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    have hdz : |z b - z a| ≤ ρ := by rw [abs_sub_comm]; exact hucz a b hat hbt hdab
    have hSb : dist (S k) b < δc := by
      have h1' : (a : ℝ) ≤ S k := by exact_mod_cast hS1 k
      have h2' : (S k : ℝ) ≤ b := by exact_mod_cast hS2 k
      rw [NNReal.dist_eq, abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
    have hSt : S k ≤ t := (hS2 k).trans hbt
    have hcS : |c (S k) - c b| ≤ ρ := hucc _ _ hSt hbt hSb
    have hvfin : eVariationOn c (Set.Icc a b) ≠ ⊤ :=
      ne_top_of_le_ne_top hVfin (eVariationOn.mono c (Set.Icc_subset_Icc bot_le hbt))
    have hcSv : |c (S k) - c b| ≤ v := by
      have := eVariationOn.edist_le c (s := Set.Icc a b) ⟨hS1 k, hS2 k⟩ ⟨hab, le_rfl⟩
      rw [← Real.dist_eq, dist_edist]
      exact ENNReal.toReal_mono hvfin this
    set o := max (z b) (c (S k)) - z b with ho
    have ho0 : 0 ≤ o := sub_nonneg.mpr (le_max_left _ _)
    have hoc : o ≤ |c (S k) - c b| := by
      rcases le_total (c (S k)) (z b) with h | h
      · rw [ho, max_eq_left h, sub_self]; exact abs_nonneg _
      · rw [ho, max_eq_right h]
        exact le_trans (by linarith [hzc b]) (le_abs_self _)
    have hoρ : o ≤ ρ := hoc.trans hcS
    have hov : o ≤ v := hoc.trans hcSv
    have hst := step hF (hmod := hmod) (hC2 := hC2) (hab := hab) (hbt := hbt) (za := z a) (zb := z b)
      (m := c (S k)) (hzc a) (hzc b) (fun s a1 a2 => hS3 k s a1 a2) (hzB a hat) (hzB b hbt)
      (hcB _ hSt) (by linarith) (by linarith) (by
        have : |max (z b) (c (S k)) - z a| ≤ o + |z b - z a| := by
          have := abs_add_le (max (z b) (c (S k)) - z b) (z b - z a)
          rw [abs_of_nonneg ho0] at this
          have e : max (z b) (c (S k)) - z b + (z b - z a) = max (z b) (c (S k)) - z a := by ring
          rw [e] at this; exact this
        linarith)
    rw [← ho] at hst
    have hv0 : 0 ≤ v := ENNReal.toReal_nonneg
    have P1 : o * o ≤ ρ * v := mul_le_mul hoρ hov ho0 hρ.le
    have P2 : o * |z b - z a| ≤ v * ρ := mul_le_mul hov hdz (abs_nonneg _) hv0
    have P3 : ρ * v ≤ v := mul_le_of_le_one_left hv0 hρ1
    have q1 := mul_le_mul_of_nonneg_left P1 hC20
    have q2 := mul_le_mul_of_nonneg_left P2 hC20
    have q3 := mul_le_mul_of_nonneg_left hov hε.le
    have q4 := mul_le_mul_of_nonneg_left (P1.trans P3) hε.le
    refine hst.trans ?_
    linarith

  have hsumDt : ∑ k ∈ Finset.range (gN n t), ((gp n t (k + 1) : ℝ) - gp n t k) ≤ t := by
    rw [Finset.sum_range_sub (fun k => (gp n t k : ℝ)), gp_zero]
    simp only [NNReal.coe_zero, sub_zero]
    exact_mod_cast gp_le n t _
  have hsumV : ∑ k ∈ Finset.range (gN n t),
      (eVariationOn c (Set.Icc (gp n t k) (gp n t (k + 1)))).toReal ≤ V := by
    rw [← ENNReal.toReal_sum (fun k _ => ne_top_of_le_ne_top hVfin
      (eVariationOn.mono c (Set.Icc_subset_Icc bot_le (gp_le n t (k + 1))))),
      evar_sum c (gp n t) (gp_mono_succ n t)]
    exact ENNReal.toReal_mono hVfin (eVariationOn.mono c (Set.Icc_subset_Icc bot_le (gp_le n t _)))
  have hsum := Finset.sum_le_sum (fun k (_ : k ∈ Finset.range (gN n t)) => hEk k)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum
  refine (Finset.abs_sum_le_sum_abs _ _).trans (hsum.trans ?_)
  set D := ∑ k ∈ Finset.range (gN n t), (z (gp n t (k + 1)) - z (gp n t k)) ^ 2 with hD
  have hD0 : 0 ≤ D := Finset.sum_nonneg (fun k _ => sq_nonneg _)
  have hA0 : 0 ≤ 3 / 2 * C2 * ρ + 3 * ε := by positivity
  have r1 := mul_le_mul_of_nonneg_left hsumV hA0
  have r2 := mul_le_mul_of_nonneg_left hsumDt hε.le
  have h2ε : 2 * ε ≤ η := by
    have : 0 ≤ ε * (3 * V + t) := mul_nonneg hε.le (by positivity)
    linarith
  have r3 := mul_le_mul_of_nonneg_right h2ε hD0
  have r4 : 0 ≤ ρ * C2 * V := by positivity
  linarith

end PeskirShiryaev.LocalTime.LT

end

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal ENNReal Topology
open PeskirShiryaev.LocalTime PeskirShiryaev.LocalTime.LT

theorem solution 
    {c : ℝ≥0 → ℝ} (hc : RegularCurve c) {F Ft Fx Fxx : ℝ≥0 → ℝ → ℝ}
    (hF : C12Above c F Ft Fx Fxx) {z : ℝ≥0 → ℝ} (hz : Continuous z) (hzc : ∀ t, c t ≤ z t)
    (t : ℝ≥0) :
    ∀ η > 0, ∃ n₀ : ℕ, ∀ n ≥ n₀,
      |∑ k ∈ Finset.range (gN n t),
          (F (gp n t (k + 1)) (z (gp n t (k + 1))) - F (gp n t k) (z (gp n t k))
            - Ft (gp n t k) (z (gp n t k)) * ((gp n t (k + 1) : ℝ) - gp n t k)
            - Fx (gp n t k) (z (gp n t k)) * (z (gp n t (k + 1)) - z (gp n t k))
            - (1 / 2 : ℝ) * Fxx (gp n t k) (z (gp n t k)) *
                (z (gp n t (k + 1)) - z (gp n t k)) ^ 2)|
        ≤ η * (1 + ∑ k ∈ Finset.range (gN n t), (z (gp n t (k + 1)) - z (gp n t k)) ^ 2) :=
  PeskirShiryaev.LocalTime.LT.taylor_sum_above_pf hc hF hz hzc t
