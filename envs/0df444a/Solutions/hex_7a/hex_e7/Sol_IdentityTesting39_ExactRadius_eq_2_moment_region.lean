-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.eq_2_moment_region
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:38:05.83969+00:00
-- url     : https://prove2.me/submissions/6bc1a048-5be5-40bb-8308-846c6d758cd3

import Definitions.hex_15.hex_ec.Def_IdentityTesting39_ExactRadius_ScalarMoments

open MeasureTheory
open scoped ENNReal



namespace EQ2

/-- integral against a finite atomic law -/
lemma integral_finite {κ : Type} [Fintype κ] (w : κ → ℝ) (u : κ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (f : ℝ → ℝ) :
    ∫ x, f x ∂(∑ i, ENNReal.ofReal (w i) • Measure.dirac (u i)) = ∑ i, w i * f (u i) := by
  rw [integral_finsetSum_measure]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal (hw i), smul_eq_mul]
  · intro i _
    exact (integrable_dirac (by simp)).smul_measure (by simp)

lemma moments_finite (q : ℝ) {κ : Type} [Fintype κ] (w : κ → ℝ) (u : κ → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hs : ∑ i, w i = 1) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1) :
    IdentityTesting39.ExactRadius.ScalarMoments q (∑ i, w i * u i) (∑ i, w i * (u i - q)^2)
      (∑ i, w i * max (u i - q) 0) (∑ i, w i * max (q - u i) 0) := by
  refine ⟨∑ i, ENNReal.ofReal (w i) • Measure.dirac (u i), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · constructor
    rw [Measure.coe_finsetSum, Finset.sum_apply]
    simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => hw i), hs, ENNReal.ofReal_one]
  · rw [ae_iff, Measure.coe_finsetSum, Finset.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    have hm : MeasurableSet {a : ℝ | a ∉ Set.Icc (0:ℝ) 1} := measurableSet_Icc.compl
    rw [Measure.smul_apply, Measure.dirac_apply' _ hm]
    simp only [Set.indicator, Set.mem_setOf_eq, smul_eq_mul]
    simp [hu i]
  · rw [integral_finite w u hw]
  · rw [integral_finite w u hw]
  · rw [integral_finite w u hw]
  · rw [integral_finite w u hw]


lemma quad_disc (z A s : ℝ) (hz : 0 ≤ z) (hA0 : z = 0 → A = 0)
    (h : ∀ t : ℝ, 0 ≤ s - 2*t*A + t^2*z) : A^2 ≤ z*s := by
  rcases hz.eq_or_lt with h0 | hpos
  · subst h0; simp [hA0 rfl]
  · have := h (A/z)
    have e1 : s - 2*(A/z)*A + (A/z)^2*z = s - A^2/z := by field_simp; ring
    rw [e1] at this
    have : A^2/z ≤ s := by linarith
    rw [div_le_iff₀ hpos] at this
    linarith

section MC
variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

lemma intble (hs : ∀ᵐ u ∂μ, u ∈ Set.Icc (0:ℝ) 1) (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ)
    (hC : ∀ u ∈ Set.Icc (0:ℝ) 1, |f u| ≤ C) : Integrable f μ := by
  refine Integrable.of_bound hf.aestronglyMeasurable C ?_
  filter_upwards [hs] with u hu
  rw [Real.norm_eq_abs]; exact hC u hu

end MC

end EQ2



namespace EQ2

lemma moments_to_cone (q r w e d : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1)
    (h : IdentityTesting39.ExactRadius.ScalarMoments q r w e d) :
    IdentityTesting39.ExactRadius.ScalarCone q r w e := by
  obtain ⟨μ, hμ, hs, hr, hw, he, -⟩ := h
  have hI := intble μ hs
  obtain ⟨hq0, hq1⟩ := hq
  have iu : Integrable (fun u : ℝ => u) μ :=
    hI _ measurable_id 1 (fun u hu => by rw [abs_le]; constructor <;> linarith [hu.1, hu.2])
  have iu2 : Integrable (fun u : ℝ => u^2) μ :=
    hI _ (by fun_prop) 1 (fun u hu => by
      rw [abs_le]; constructor <;> nlinarith [hu.1, hu.2])
  have iuq : Integrable (fun u : ℝ => (u-q)^2) μ :=
    hI _ (by fun_prop) 1 (fun u hu => by
      rw [abs_le]; constructor <;> nlinarith [hu.1, hu.2])
  have iex : Integrable (fun u : ℝ => max (u - q) 0) μ :=
    hI _ (by fun_prop) 1 (fun u hu => by
      rw [abs_le]; constructor
      · linarith [le_max_right (u-q) 0]
      · exact max_le (by linarith [hu.2]) (by norm_num))
  -- second moment
  have hS : ∫ u, u^2 ∂μ = w + 2*q*r - q^2 := by
    have : (fun u : ℝ => u^2) = fun u => (u-q)^2 + (2*q*u - q^2) := by funext u; ring
    have i2 : Integrable (fun u : ℝ => 2*q*u - q^2) μ := (iu.const_mul (2*q)).sub (integrable_const _)
    rw [this, integral_add iuq i2,
      integral_sub (iu.const_mul (2*q)) (integrable_const _), integral_const_mul,
      integral_const]
    simp [hw, hr]; ring
  unfold IdentityTesting39.ExactRadius.ScalarCone
  split_ifs with hq00
  · subst hq00
    refine ⟨?_, ?_, ?_⟩
    · rw [he, hr]; refine integral_congr_ae ?_
      filter_upwards [hs] with u hu; simp [hu.1]
    · have h0 : 0 ≤ ∫ u, (u - r)^2 ∂μ := integral_nonneg fun u => sq_nonneg _
      have : (fun u : ℝ => (u-r)^2) = fun u => u^2 - (2*r*u - r^2) := by funext u; ring
      have i2 : Integrable (fun u : ℝ => 2*r*u - r^2) μ :=
        (iu.const_mul (2*r)).sub (integrable_const _)
      rw [this, integral_sub iu2 i2,
        integral_sub (iu.const_mul (2*r)) (integrable_const _), integral_const_mul,
        integral_const, hS, ← hr] at h0
      simp at h0; nlinarith
    · have : ∫ u, u^2 ∂μ ≤ ∫ u, u ∂μ := by
        refine integral_mono_ae iu2 iu ?_
        filter_upwards [hs] with u hu; nlinarith [hu.1, hu.2]
      rw [hS] at this; simp at this; linarith
  · have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq00)
    set g : ℝ → ℝ := fun u => if q ≤ u then 1 else 0 with hg
    have gm : Measurable g := Measurable.ite (measurableSet_le measurable_const measurable_id)
      measurable_const measurable_const
    have g01 : ∀ u, 0 ≤ g u ∧ g u ≤ 1 := fun u => by simp only [hg]; split_ifs <;> norm_num
    have ig : Integrable g μ := hI _ gm 1 (fun u _ => by
      rw [abs_le]; constructor <;> linarith [g01 u])
    have igu : Integrable (fun u => g u * u) μ := hI _ (gm.mul measurable_id) 1 (fun u hu => by
      rw [abs_le]; constructor <;> nlinarith [g01 u, hu.1, hu.2])
    have igu2 : Integrable (fun u => g u * u^2) μ := hI _ (gm.mul (by fun_prop)) 1 (fun u hu => by
      rw [abs_le]; constructor <;> nlinarith [g01 u, hu.1, hu.2, mul_nonneg (g01 u).1 (sq_nonneg u)])
    have ihu : Integrable (fun u => (1 - g u) * u) μ :=
      hI _ ((measurable_const.sub gm).mul measurable_id) 1 (fun u hu => by
      rw [abs_le]; constructor <;> nlinarith [g01 u, hu.1, hu.2])
    have ihu2 : Integrable (fun u => (1 - g u) * u^2) μ :=
      hI _ ((measurable_const.sub gm).mul (by fun_prop)) 1 (fun u hu => by
      rw [abs_le]; constructor <;> nlinarith [g01 u, hu.1, hu.2,
        mul_nonneg (sub_nonneg.2 (g01 u).2) (sq_nonneg u)])
    set z := ∫ u, g u ∂μ with hz
    set A := ∫ u, g u * u ∂μ with hA
    set s₁ := ∫ u, g u * u^2 ∂μ with hs1
    set s₂ := ∫ u, (1 - g u) * u^2 ∂μ with hs2
    -- e = A - q z
    have heA : e = A - q*z := by
      rw [he, hA, hz, ← integral_const_mul, ← integral_sub igu (ig.const_mul q)]
      refine integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      simp only [hg]; split_ifs with h1
      · simp; linarith
      · simp; linarith
    have hB : ∫ u, (1 - g u) * u ∂μ = r - A := by
      rw [hr, hA, ← integral_sub iu igu]
      congr 1; funext u; ring
    have hss : s₁ + s₂ = w + 2*q*r - q^2 := by
      rw [hs1, hs2, ← integral_add igu2 ihu2, ← hS]; congr 1; funext u; ring
    have z0 : 0 ≤ z := integral_nonneg fun u => (g01 u).1
    have z1 : z ≤ 1 := by
      have := integral_mono ig (integrable_const (1:ℝ)) (fun u => (g01 u).2)
      simpa using this
    have hqzA : q*z ≤ A := by
      rw [hz, hA, ← integral_const_mul]
      refine integral_mono_ae (ig.const_mul q) igu ?_
      filter_upwards [hs] with u hu
      simp only [hg]; split_ifs with h1 <;> simp [h1]
    have hAz : A ≤ z := by
      refine integral_mono_ae igu ig ?_
      filter_upwards [hs] with u hu
      simp only [hg]; split_ifs with h1 <;> simp [hu.2]
    have hB0 : 0 ≤ r - A := by
      rw [← hB]; refine integral_nonneg_of_ae ?_
      filter_upwards [hs] with u hu
      exact mul_nonneg (sub_nonneg.2 (g01 u).2) hu.1
    have hBq : r - A ≤ q*(1-z) := by
      have ih : Integrable (fun u => q * (1 - g u)) μ := ((integrable_const _).sub ig).const_mul q
      have : q * (1 - z) = ∫ u, q * (1 - g u) ∂μ := by
        rw [integral_const_mul, integral_sub (integrable_const _) ig]; simp [hz]
      rw [← hB, this]
      refine integral_mono_ae ihu ih ?_
      filter_upwards [hs] with u hu
      simp only [hg]; split_ifs with h1
      · simp
      · push_neg at h1; nlinarith [hu.1]
    have hs10 : 0 ≤ s₁ := integral_nonneg fun u => mul_nonneg (g01 u).1 (sq_nonneg u)
    have hs20 : 0 ≤ s₂ := integral_nonneg fun u => mul_nonneg (sub_nonneg.2 (g01 u).2) (sq_nonneg u)
    have hCS1 : A^2 ≤ z*s₁ := by
      refine quad_disc z A s₁ z0 (fun h0 => le_antisymm (h0 ▸ hAz) (by nlinarith)) fun t => ?_
      have h0 : 0 ≤ ∫ u, g u * (u - t)^2 ∂μ :=
        integral_nonneg fun u => mul_nonneg (g01 u).1 (sq_nonneg _)
      have : (fun u => g u * (u - t)^2) = fun u => g u * u^2 - (2*t * (g u * u) - t^2 * g u) := by
        funext u; ring
      have i2 : Integrable (fun u => 2*t * (g u * u) - t^2 * g u) μ :=
        (igu.const_mul _).sub (ig.const_mul _)
      rw [this, integral_sub igu2 i2,
        integral_sub (igu.const_mul _) (ig.const_mul _), integral_const_mul, integral_const_mul] at h0
      linarith
    have hCS2 : (r - A)^2 ≤ (1-z)*s₂ := by
      have hz1 : 1 - (z:ℝ) = ∫ u, (1 - g u) ∂μ := by
        rw [integral_sub (integrable_const _) ig]; simp [hz]
      refine quad_disc (1-z) (r-A) s₂ (by linarith)
        (fun h0 => le_antisymm (by nlinarith) hB0) fun t => ?_
      have ih : Integrable (fun u => 1 - g u) μ := (integrable_const _).sub ig
      have h0 : 0 ≤ ∫ u, (1 - g u) * (u - t)^2 ∂μ :=
        integral_nonneg fun u => mul_nonneg (sub_nonneg.2 (g01 u).2) (sq_nonneg _)
      have : (fun u => (1 - g u) * (u - t)^2) =
          fun u => (1 - g u) * u^2 - (2*t * ((1 - g u) * u) - t^2 * (1 - g u)) := by
        funext u; ring
      have i2 : Integrable (fun u => 2*t * ((1 - g u) * u) - t^2 * (1 - g u)) μ :=
        (ihu.const_mul _).sub (ih.const_mul _)
      rw [this, integral_sub ihu2 i2,
        integral_sub (ihu.const_mul _) (ih.const_mul _), integral_const_mul, integral_const_mul,
        hB, ← hz1] at h0
      linarith
    have hup : w + 2*q*r - q^2 ≤ q*r + e := by
      have i2 : Integrable (fun u => q * u + max (u - q) 0) μ := (iu.const_mul q).add iex
      rw [← hS, hr, he, ← integral_const_mul, ← integral_add (iu.const_mul q) iex]
      refine integral_mono_ae iu2 i2 ?_
      filter_upwards [hs] with u hu
      rcases le_total q u with h1 | h1
      · rw [max_eq_left (by linarith)]; nlinarith [hu.2]
      · rw [max_eq_right (by linarith)]; nlinarith [hu.1]
    refine ⟨z, s₁, s₂, ⟨z0, z1⟩, hs10, hs20, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [heA]; linarith
    · rw [heA]; linarith
    · rw [heA]; linarith
    · rw [heA]; linarith
    · rw [heA]; ring_nf; ring_nf at hCS1; linarith
    · rw [heA]; ring_nf; ring_nf at hCS2; linarith
    · linarith
    · exact hup

end EQ2



namespace EQ2

open IdentityTesting39.ExactRadius

lemma hull_of_finite (q r w e : ℝ) {κ : Type} [Fintype κ] (wt u : κ → ℝ) (hw : ∀ i, 0 ≤ wt i)
    (hs : ∑ i, wt i = 1) (hu : ∀ i, u i ∈ Set.Icc (0:ℝ) 1)
    (h0 : ∑ i, wt i * u i = r) (h1 : ∑ i, wt i * u i ^ 2 = w + 2*q*r - q^2)
    (h2 : ∑ i, wt i * max (u i - q) 0 = e) :
    ![r,w,e] ∈ convexHull ℝ (momentCurve q '' Set.Icc (0 : ℝ) 1) := by
  rw [mem_convexHull_iff_exists_fintype]
  refine ⟨κ, inferInstance, wt, fun i => momentCurve q (u i), hw, hs,
    fun i => ⟨u i, hu i, rfl⟩, ?_⟩
  have h1' : ∑ i, wt i * (u i - q)^2 = w := by
    have : ∀ i, wt i * (u i - q)^2 = wt i * u i ^ 2 - 2*q*(wt i * u i) + q^2 * wt i := by
      intro i; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, h1, h0, hs]
    ring
  ext j
  fin_cases j
  · simp [momentCurve, Finset.sum_apply, h0]
  · simp [momentCurve, Finset.sum_apply, h1']
  · simp [momentCurve, Finset.sum_apply, h2]

lemma cone_to_hull (q r w e : ℝ) (hq : q ∈ Set.Icc (0:ℝ) 1) (h : ScalarCone q r w e) :
    ![r,w,e] ∈ convexHull ℝ (momentCurve q '' Set.Icc (0 : ℝ) 1) := by
  obtain ⟨hq0, hq1⟩ := hq
  unfold ScalarCone at h
  split_ifs at h with hq00
  · subst hq00
    obtain ⟨her, hrw, hwr⟩ := h
    have hr0 : 0 ≤ r := by nlinarith
    have hr1 : r ≤ 1 := by nlinarith
    set θ := (w - r^2)/(r - r^2) with hθ
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by nlinarith)
    have hθ1 : θ ≤ 1 := by
      rcases (show 0 ≤ r - r^2 by nlinarith).eq_or_lt with h0 | h0
      · rw [hθ, ← h0]; simp
      · rw [hθ, div_le_one h0]; linarith
    have hkey : r^2 + θ*(r - r^2) = w := by
      rcases (show 0 ≤ r - r^2 by nlinarith).eq_or_lt with h0 | h0
      · rw [← h0]; linarith
      · rw [hθ, div_mul_cancel₀ _ h0.ne']; ring
    refine hull_of_finite 0 r w e ![1-θ, θ*r, θ*(1-r)] ![r, 1, 0] ?_ ?_ ?_ ?_ ?_ ?_
    · intro i; fin_cases i <;> simp <;> nlinarith
    · simp [Fin.sum_univ_succ]; ring
    · intro i; fin_cases i <;> simp [hr0, hr1]
    · simp [Fin.sum_univ_succ]; ring
    · simp [Fin.sum_univ_succ]; linarith
    · simp [Fin.sum_univ_succ, max_eq_left hr0, her]; ring
  · have hqpos : 0 < q := lt_of_le_of_ne hq0 (Ne.symm hq00)
    obtain ⟨z, s₁, s₂, ⟨hz0, hz1⟩, hs10, hs20, hA1, hA2, hB1, hB2, hC1, hC2, hS1, hS2⟩ := h
    set A := e + q*z with hA
    set B := r - e - q*z with hB
    set S := w + 2*q*r - q^2 with hS
    have he0 : 0 ≤ e := by linarith
    have hqz0 : 0 ≤ q*z := mul_nonneg hq0 hz0
    have hAz0 : z = 0 → A = 0 := fun h0 => by
      have : q*z = 0 := by rw [h0, mul_zero]
      linarith
    have hBz1 : 1 - z = 0 → B = 0 := fun h0 => le_antisymm (by nlinarith) hB1
    set t1 := A/z with ht1
    set t2 := B/(1-z) with ht2
    set x := e/(1-q) with hx
    set y := B/q with hy
    have hzt1 : z * t1 = A := by
      rcases hz0.eq_or_lt with h0 | h0
      · rw [← h0, hAz0 h0.symm]; simp
      · rw [ht1, mul_div_cancel₀ _ h0.ne']
    have hzt2 : (1-z) * t2 = B := by
      rcases (show 0 ≤ 1 - z by linarith).eq_or_lt with h0 | h0
      · rw [← h0, hBz1 h0.symm]; simp
      · rw [ht2, mul_div_cancel₀ _ h0.ne']
    have hxq : x * (1-q) = e := by
      rcases (show 0 ≤ 1 - q by linarith).eq_or_lt with h0 | h0
      · have : q = 1 := by linarith
        subst this; simp at hx; nlinarith
      · rw [hx, div_mul_cancel₀ _ h0.ne']
    have hyq : y * q = B := by rw [hy, div_mul_cancel₀ _ hqpos.ne']
    have hx0 : 0 ≤ x := div_nonneg he0 (by linarith)
    have hxz : x ≤ z := by
      rcases (show 0 ≤ 1 - q by linarith).eq_or_lt with h0 | h0
      · rw [hx, ← h0]; simp [hz0]
      · rw [hx, div_le_iff₀ h0]; linarith
    have hy0 : 0 ≤ y := div_nonneg hB1 hq0
    have hyz : y ≤ 1 - z := by rw [hy, div_le_iff₀ hqpos]; linarith
    have ht10 : 0 ≤ t1 := div_nonneg (le_trans hqz0 hA1) hz0

    have ht11 : t1 ≤ 1 := by
      rcases hz0.eq_or_lt with h0 | h0
      · rw [ht1, ← h0]; simp
      · rw [ht1, div_le_one h0]; linarith
    have ht1q : 0 < z → q ≤ t1 := fun h0 => by rw [ht1, le_div_iff₀ h0]; linarith
    have ht20 : 0 ≤ t2 := div_nonneg hB1 (by linarith)
    have ht2q : t2 ≤ q := by
      rcases (show 0 ≤ 1 - z by linarith).eq_or_lt with h0 | h0
      · rw [ht2, ← h0]; simp [hq0]
      · rw [ht2, div_le_iff₀ h0]; linarith
    set m := z*t1^2 + (1-z)*t2^2 with hm
    have hm1 : z*t1^2 ≤ s₁ := by
      rcases hz0.eq_or_lt with h0 | h0
      · rw [← h0]; simp [hs10]
      · have : z*t1^2 * z = A^2 := by rw [← hzt1]; ring
        exact le_of_mul_le_mul_right (by linarith : z*t1^2*z ≤ s₁*z) h0
    have hm2 : (1-z)*t2^2 ≤ s₂ := by
      rcases (show 0 ≤ 1 - z by linarith).eq_or_lt with h0 | h0
      · rw [← h0]; simp [hs20]
      · have : (1-z)*t2^2 * (1-z) = B^2 := by rw [← hzt2]; ring
        exact le_of_mul_le_mul_right (by linarith : (1-z)*t2^2*(1-z) ≤ s₂*(1-z)) h0
    set U := q*r + e with hU
    have hmS : m ≤ S := by linarith
    set θ := (S - m)/(U - m) with hθ
    have hθ0 : 0 ≤ θ := div_nonneg (by linarith) (by linarith)
    have hθ1 : θ ≤ 1 := by
      rcases (show 0 ≤ U - m by linarith).eq_or_lt with h0 | h0
      · rw [hθ, ← h0]; simp
      · rw [hθ, div_le_one h0]; linarith
    have hθS : m + θ*(U - m) = S := by
      rcases (show 0 ≤ U - m by linarith).eq_or_lt with h0 | h0
      · rw [← h0]; linarith
      · rw [hθ, div_mul_cancel₀ _ h0.ne']; ring
    have hex1 : (1-θ)*z * max (t1 - q) 0 = (1-θ)*e := by
      rcases hz0.eq_or_lt with h0 | h0
      · have : A = 0 := hAz0 h0.symm
        have he : e = 0 := by
          have : q*z = 0 := by rw [← h0, mul_zero]
          linarith
        rw [← h0, he]; simp
      · rw [max_eq_left (by linarith [ht1q h0])]
        have : z*(t1 - q) = e := by rw [mul_sub, hzt1]; ring
        rw [mul_assoc, this]
    have hUeq : z*q^2 - x*q^2 + x + y*q^2 = U := by
      rw [hU]
      linear_combination (1+q)*hxq + q*hyq + q*hB
    refine hull_of_finite q r w e
      ![(1-θ)*z, (1-θ)*(1-z), θ*(z-x), θ*x, θ*y, θ*(1-z-y)] ![t1, t2, q, 1, q, 0]
      ?_ ?_ ?_ ?_ ?_ ?_
    · intro i; fin_cases i <;> simp
      · exact mul_nonneg (by linarith) hz0
      · exact mul_nonneg (by linarith) (by linarith)
      · exact mul_nonneg hθ0 (by linarith)
      · exact mul_nonneg hθ0 hx0
      · exact mul_nonneg hθ0 hy0
      · exact mul_nonneg hθ0 (by linarith)
    · simp [Fin.sum_univ_succ]; ring
    · intro i; fin_cases i <;> simp
      · exact ⟨ht10, ht11⟩
      · exact ⟨ht20, by linarith⟩
      · exact ⟨hq0, hq1⟩
      · exact ⟨hq0, hq1⟩
    · simp [Fin.sum_univ_succ]
      linear_combination (1-θ)*hzt1 + (1-θ)*hzt2 + θ*hxq + θ*hyq
    · simp [Fin.sum_univ_succ]
      linear_combination hθS + θ*hUeq
    · simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_succ, Fin.succ_zero_eq_one,
        Matrix.cons_val_one, Matrix.head_cons]
      have e2 : max (t2 - q) 0 = 0 := max_eq_right (by linarith)
      have e3 : max (q - q) 0 = 0 := by simp
      have e4 : max (1 - q) 0 = 1 - q := max_eq_left (by linarith)
      have e5 : max (0 - q) 0 = 0 := max_eq_right (by linarith)
      simp only [e2, e3, e4, e5] at *
      rw [hex1]
      linear_combination θ*hxq

end EQ2



namespace EQ2
open IdentityTesting39.ExactRadius

lemma hull_to_moments (q r w e : ℝ)
    (h : ![r,w,e] ∈ convexHull ℝ (momentCurve q '' Set.Icc (0 : ℝ) 1)) :
    ScalarMoments q r w e (q-r+e) := by
  obtain ⟨κ, _, wt, z, hw, hs, hz, hsum⟩ := mem_convexHull_iff_exists_fintype.1 h
  choose u hu hzu using hz
  have h0 := congrFun hsum 0
  have h1 := congrFun hsum 1
  have h2 := congrFun hsum 2
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ← hzu, momentCurve] at h0 h1 h2
  simp at h0 h1 h2
  have hd : ∑ i, wt i * max (q - u i) 0 = q - r + e := by
    have : ∀ i, wt i * max (q - u i) 0 = q * wt i - wt i * u i + wt i * max (u i - q) 0 := by
      intro i
      rcases le_total q (u i) with h' | h'
      · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
      · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
    simp only [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, hs, h0, h2]
    ring
  have := moments_finite q wt u hw hs hu
  rw [h0, h1, h2, hd] at this
  exact this

lemma deficit_eq (q r w e d : ℝ) (h : ScalarMoments q r w e d) : d = q - r + e := by
  obtain ⟨μ, hμ, hs, hr, -, he, hd⟩ := h
  have hI := intble μ hs
  have iu : Integrable (fun u : ℝ => u) μ :=
    hI _ measurable_id 1 (fun u hu => by rw [abs_le]; constructor <;> linarith [hu.1, hu.2])
  have iex : Integrable (fun u : ℝ => max (u - q) 0) μ :=
    hI _ (by fun_prop) (1 + |q|) (fun u hu => by
      rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by linarith [hu.2, neg_abs_le q]) (by positivity))
  have i2 : Integrable (fun u : ℝ => q - u + max (u - q) 0) μ :=
    ((integrable_const q).sub iu).add iex
  have : (fun u : ℝ => max (q - u) 0) = fun u => q - u + max (u - q) 0 := by
    funext u
    rcases le_total q u with h' | h'
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have i3 : Integrable (fun u : ℝ => q - u) μ := (integrable_const q).sub iu
  rw [hd, this, integral_add i3 iex, integral_sub (integrable_const q) iu, hr, he]
  simp

end EQ2

open IdentityTesting39.ExactRadius in
theorem solution (q r w e : ℝ) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    (ScalarMoments q r w e (q-r+e) ↔
      ![r,w,e] ∈ convexHull ℝ (momentCurve q '' Set.Icc (0 : ℝ) 1)) ∧
    (ScalarMoments q r w e (q-r+e) ↔ ScalarCone q r w e) ∧
    (∀ d, ScalarMoments q r w e d → d = q-r+e) ∧
    (∀ z : ℝ, (q+1)*(e+q*z)-q*z+q*(r-e-q*z) = q*r+e) := by
  refine ⟨⟨fun h => EQ2.cone_to_hull q r w e hq (EQ2.moments_to_cone q r w e _ hq h),
      EQ2.hull_to_moments q r w e⟩,
    ⟨EQ2.moments_to_cone q r w e _ hq,
      fun h => EQ2.hull_to_moments q r w e (EQ2.cone_to_hull q r w e hq h)⟩,
    fun d h => EQ2.deficit_eq q r w e d h, fun z => by ring⟩
