-- Prove2me | solution 1 for JLPot.reg_convex
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T19:53:36.237419+00:00
-- url     : https://prove2.me/submissions/be14f8ea-e57b-4f7e-a34e-9042c425329c

import Mathlib
import Definitions.hex_1f.hex_c7.Def_JLPot_Framework

open MeasureTheory Set Filter Topology ProbabilityTheory

set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false


namespace RCAux

/-- Second-order product lemma. -/
theorem al {ι : Type*} [DecidableEq ι] (A : Finset ι) (hk : 2 ≤ A.card) (z : ι → ℝ) (w : ℝ)
    (hz : ∀ j ∈ A, 0 < z j) (hzw : ∀ j ∈ A, z j ≤ w) (δ : ℝ) (hδ : 0 < δ)
    (h : ∀ x : ℝ, |x| < δ → ∏ j ∈ A, (1 - x * z j) ≤ (1 - x * w) ^ (A.card - 1)) : False := by
  set k := A.card with hkdef
  obtain ⟨j0, hj0⟩ : A.Nonempty := Finset.card_pos.mp (by omega)
  have hw : 0 < w := lt_of_lt_of_le (hz j0 hj0) (hzw j0 hj0)
  -- Step 1: first order
  set P : ℝ → ℝ := fun x => ∏ j ∈ A, (1 - x * z j) - (1 - x * w) ^ (k - 1) with hP
  have hPd : HasDerivAt P (-(∑ j ∈ A, z j) + ((k - 1 : ℕ) : ℝ) * w) 0 := by
    have h1 := HasDerivAt.fun_finsetProd (u := A) (f := fun j x => 1 - x * z j) (f' := fun j => -z j)
        (x := (0:ℝ)) (fun i _ => by
          have := ((hasDerivAt_id (0:ℝ)).mul_const (z i)).const_sub 1
          simpa using this)
    have h2 := (((hasDerivAt_id (0:ℝ)).mul_const w).const_sub 1).fun_pow (k - 1)
    exact (h1.fun_sub h2).congr_deriv (by simp [Finset.sum_neg_distrib])
  have hmax : IsLocalMax P 0 := by
    have : ∀ᶠ x in 𝓝 (0:ℝ), |x| < δ := by
      have := Metric.ball_mem_nhds (0:ℝ) hδ
      filter_upwards [this] with x hx
      simpa [Real.dist_eq] using hx
    filter_upwards [this] with x hx
    have := h x hx
    simp only [hP, zero_mul, sub_zero, Finset.prod_const_one, one_pow, sub_self]
    linarith
  have hfo := hmax.hasDerivAt_eq_zero hPd
  have hZ : ∑ j ∈ A, z j = ((k - 1 : ℕ) : ℝ) * w := by
    linarith
  -- Step 2: second order
  have hsq : ∑ j ∈ A, z j ^ 2 < ((k - 1 : ℕ) : ℝ) * w ^ 2 := by
    by_contra hc
    push Not at hc
    have hle : ∀ j ∈ A, 0 ≤ z j * (w - z j) := fun j hj =>
      mul_nonneg (hz j hj).le (by linarith [hzw j hj])
    have hsum : ∑ j ∈ A, z j * (w - z j) = ((k - 1 : ℕ) : ℝ) * w ^ 2 - ∑ j ∈ A, z j ^ 2 := by
      have : ∑ j ∈ A, z j * (w - z j) = (∑ j ∈ A, z j) * w - ∑ j ∈ A, z j ^ 2 := by
        rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl; intro j _; ring
      rw [this, hZ]; ring
    have h0 : ∑ j ∈ A, z j * (w - z j) = 0 := by
      have := Finset.sum_nonneg hle
      linarith
    have heq := (Finset.sum_eq_zero_iff_of_nonneg hle).mp h0
    have hzeq : ∀ j ∈ A, z j = w := by
      intro j hj
      have := heq j hj
      rcases mul_eq_zero.mp this with h' | h'
      · exact absurd h' (hz j hj).ne'
      · linarith
    have : ∑ j ∈ A, z j = (k : ℝ) * w := by
      rw [Finset.sum_congr rfl hzeq]; simp [hkdef]
    rw [hZ] at this
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hk1] at this
    nlinarith
  set Q : ℝ → ℝ := fun x => ∏ j ∈ A, (1 - x * z j ^ 2) - (1 - x * w ^ 2) ^ (k - 1) with hQ
  have hQd : HasDerivAt Q (-(∑ j ∈ A, z j ^ 2) + ((k - 1 : ℕ) : ℝ) * w ^ 2) 0 := by
    have h1 := HasDerivAt.fun_finsetProd (u := A) (f := fun j x => 1 - x * z j ^ 2)
        (f' := fun j => -z j ^ 2) (x := (0:ℝ)) (fun i _ => by
          have := ((hasDerivAt_id (0:ℝ)).mul_const (z i ^ 2)).const_sub 1
          simpa using this)
    have h2 := (((hasDerivAt_id (0:ℝ)).mul_const (w ^ 2)).const_sub 1).fun_pow (k - 1)
    exact (h1.fun_sub h2).congr_deriv (by simp [Finset.sum_neg_distrib])
  have hd : 0 < -(∑ j ∈ A, z j ^ 2) + ((k - 1 : ℕ) : ℝ) * w ^ 2 := by linarith
  have ht := hQd.tendsto_slope_zero_right
  have hev : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t⁻¹ • (Q (0 + t) - Q 0) := ht.eventually (lt_mem_nhds hd)
  set δ' := min δ (1 / (w + 1)) with hδ'
  have hδ'pos : 0 < δ' := lt_min hδ (by positivity)
  have hev2 : ∀ᶠ t in 𝓝[>] (0:ℝ), t < δ' ^ 2 := by
    have : Iio (δ' ^ 2) ∈ 𝓝 (0:ℝ) := Iio_mem_nhds (by positivity)
    exact mem_nhdsWithin_of_mem_nhds this
  obtain ⟨t, ht1, ht2, ht3⟩ := (hev.and (hev2.and self_mem_nhdsWithin)).exists
  replace ht3 : 0 < t := ht3
  -- show Q t ≤ 0
  set x := Real.sqrt t with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hxx : x ^ 2 = t := Real.sq_sqrt ht3.le
  have hxlt : x < δ' := by
    rw [← Real.sqrt_sq hδ'pos.le]; exact Real.sqrt_lt_sqrt ht3.le ht2
  have hxd : x < δ := lt_of_lt_of_le hxlt (min_le_left _ _)
  have hxw : x * w < 1 := by
    have : x < 1 / (w + 1) := lt_of_lt_of_le hxlt (min_le_right _ _)
    rw [lt_div_iff₀ (by linarith)] at this
    nlinarith
  have hA := h x (by rw [abs_of_nonneg hx0]; exact hxd)
  have hB := h (-x) (by rw [abs_neg, abs_of_nonneg hx0]; exact hxd)
  have hpos1 : ∀ j ∈ A, 0 ≤ 1 - x * z j := fun j hj => by
    have := mul_le_mul_of_nonneg_left (hzw j hj) hx0; linarith
  have hpos2 : ∀ j ∈ A, 0 ≤ 1 - (-x) * z j := fun j hj => by
    have := mul_nonneg hx0 (hz j hj).le; nlinarith
  have hmul := mul_le_mul hA hB (Finset.prod_nonneg hpos2)
    (pow_nonneg (by linarith) _)
  rw [← Finset.prod_mul_distrib, ← mul_pow] at hmul
  have hQt : Q t ≤ 0 := by
    simp only [hQ]
    have e1 : ∏ j ∈ A, (1 - t * z j ^ 2) = ∏ j ∈ A, ((1 - x * z j) * (1 - -x * z j)) := by
      apply Finset.prod_congr rfl; intro j _; rw [← hxx]; ring
    have e2 : (1 - t * w ^ 2) = (1 - x * w) * (1 - -x * w) := by rw [← hxx]; ring
    rw [e1, e2]; linarith
  have hQ0 : Q 0 = 0 := by simp [hQ]
  rw [zero_add, hQ0, sub_zero, smul_eq_mul] at ht1
  have : t⁻¹ * Q t ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht3.le) hQt
  linarith

/-- Local-maximum criterion for convexity. -/
theorem conv_of_locmax (g : ℝ) (f : ℝ → ℝ) (hc : ContinuousOn f (Ioi g))
    (hloc : ∀ t, g < t → ∀ m : ℝ, (∀ᶠ s in 𝓝 t, f s - m * s ≤ f t - m * t) →
      ∀ᶠ s in 𝓝 t, f s - m * s = f t - m * t) :
    ConvexOn ℝ (Ioi g) f := by
  refine convexOn_of_slope_mono_adjacent (convex_Ioi g) ?_
  intro x y z hx hz hxy hyz
  by_contra H
  push Not at H
  set m := (f z - f x) / (z - x) with hm
  set h : ℝ → ℝ := fun s => f s - m * s with hh
  have hzx : 0 < z - x := by linarith
  have hhxz : h x = h z := by
    simp only [hh, hm]; field_simp; ring
  have hhy : h x < h y := by
    simp only [hh, hm]
    rw [div_lt_div_iff₀ (by linarith) (by linarith)] at H
    rw [← sub_pos]
    have : 0 < (f y - f x) * (z - y) - (f z - f y) * (y - x) := by linarith
    have e : f y - (f z - f x) / (z - x) * y - (f x - (f z - f x) / (z - x) * x) =
        ((f y - f x) * (z - y) - (f z - f y) * (y - x)) / (z - x) := by
      field_simp; ring
    rw [e]; positivity
  have hsub : Icc x z ⊆ Ioi g := fun s hs => lt_of_lt_of_le hx hs.1
  have hcont : ContinuousOn h (Icc x z) :=
    (hc.mono hsub).sub (continuousOn_const.mul continuousOn_id)
  obtain ⟨t, htI, htmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr (by linarith)) hcont
  set K := Icc x z ∩ h ⁻¹' {h t} with hK
  have hKc : IsClosed K := hcont.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hKsub : K ⊆ Ioo x z := by
    intro s hs
    have hs1 := hs.1
    have hs2 : h s = h t := hs.2
    have hty : h y ≤ h t := htmax ⟨hxy.le, hyz.le⟩
    refine ⟨lt_of_le_of_ne hs1.1 ?_, lt_of_le_of_ne hs1.2 ?_⟩
    · rintro rfl; linarith
    · rintro rfl; linarith
  have hKo : IsOpen K := by
    rw [isOpen_iff_mem_nhds]
    intro s hs
    have hsI := hKsub hs
    have hnb : Icc x z ∈ 𝓝 s := Icc_mem_nhds hsI.1 hsI.2
    have hle : ∀ᶠ u in 𝓝 s, f u - m * u ≤ f s - m * s := by
      filter_upwards [hnb] with u hu
      have h1 : h u ≤ h t := htmax hu
      have h2 : h s = h t := hs.2
      simp only [hh] at h1 h2; linarith
    have := hloc s (lt_trans hx hsI.1) m hle
    filter_upwards [this, hnb] with u hu1 hu2
    refine ⟨hu2, ?_⟩
    show h u = h t
    have h2 : h s = h t := hs.2
    simp only [hh] at h2 ⊢; linarith
  have hcl : IsClopen K := ⟨hKc, hKo⟩
  rcases isClopen_iff.mp hcl with he | he
  · have : t ∈ K := ⟨htI, rfl⟩
    rw [he] at this; exact this
  · have : z + 1 ∈ K := by rw [he]; trivial
    have := (hKsub this).2; linarith

/-- Reciprocal of a Lipschitz function bounded below by 1. -/
theorem lip_inv (s : Set ℝ) (f : ℝ → ℝ) (K : NNReal) (hf : LipschitzOnWith K f s)
    (h1 : ∀ x ∈ s, 1 ≤ f x) : LipschitzOnWith K (fun x => 1 / f x) s := by
  refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
  have hd := hf.dist_le_mul x hx y hy
  have hx1 := h1 x hx; have hy1 := h1 y hy
  rw [Real.dist_eq] at hd ⊢
  have e : 1 / f x - 1 / f y = (f y - f x) / (f x * f y) := by field_simp
  rw [e, abs_div, abs_of_pos (by positivity : 0 < f x * f y)]
  have : |f y - f x| ≤ K * dist x y := by rw [abs_sub_comm]; exact hd
  calc |f y - f x| / (f x * f y) ≤ |f y - f x| / 1 := by
        apply div_le_div_of_nonneg_left (abs_nonneg _) one_pos; nlinarith
    _ ≤ K * dist x y := by simpa using this

/-- Quotient of Lipschitz functions. -/
theorem lip_div (s : Set ℝ) (F G : ℝ → ℝ) (KF KG : NNReal) (c : ℝ) (hc : 0 < c)
    (hF : LipschitzOnWith KF F s) (hG : LipschitzOnWith KG G s)
    (hGc : ∀ x ∈ s, c ≤ G x) (hG1 : ∀ x ∈ s, G x ≤ 1) (hF1 : ∀ x ∈ s, |F x| ≤ 1) :
    ∃ K : NNReal, LipschitzOnWith K (fun x => F x / G x) s := by
  refine ⟨⟨(KF + KG) / c ^ 2, by positivity⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_⟩
  have hdF := hF.dist_le_mul x hx y hy
  have hdG := hG.dist_le_mul x hx y hy
  rw [Real.dist_eq] at hdF hdG ⊢
  have hGx := hGc x hx; have hGy := hGc y hy
  have hGx0 : 0 < G x := lt_of_lt_of_le hc hGx
  have hGy0 : 0 < G y := lt_of_lt_of_le hc hGy
  have e : F x / G x - F y / G y = ((F x - F y) * G y + F y * (G y - G x)) / (G x * G y) := by
    field_simp; ring
  rw [e, abs_div, abs_of_pos (by positivity : 0 < G x * G y)]
  have hnum : |(F x - F y) * G y + F y * (G y - G x)| ≤ (KF + KG) * dist x y := by
    calc |(F x - F y) * G y + F y * (G y - G x)|
        ≤ |F x - F y| * |G y| + |F y| * |G y - G x| := by
          refine (abs_add_le _ _).trans ?_; rw [abs_mul, abs_mul]
      _ ≤ (KF * dist x y) * 1 + 1 * (KG * dist x y) := by
          gcongr
          · rw [abs_of_pos hGy0]; exact hG1 y hy
          · exact hF1 y hy
          · rw [abs_sub_comm]; exact hdG
      _ = (KF + KG) * dist x y := by ring
  have hden : c ^ 2 ≤ G x * G y := by nlinarith
  have hd0 : 0 ≤ (KF + KG) * dist x y := by positivity
  calc |(F x - F y) * G y + F y * (G y - G x)| / (G x * G y)
      ≤ (KF + KG) * dist x y / c ^ 2 := by
        apply div_le_div₀ hd0 hnum (by positivity) hden
    _ = (((⟨(KF + KG) / c ^ 2, by positivity⟩ : NNReal) : ℝ)) * dist x y := by
        simp; ring

end RCAux




namespace RCAux

open JLPot

variable {n : ℕ}

noncomputable def nu (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (j : Fin (n + 1)) : Measure ℝ :=
  (μ j).map Prod.snd

theorem nu_apply (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (j : Fin (n + 1)) (s : Set ℝ)
    (hs : MeasurableSet s) : nu μ j s = μ j {p | p.2 ∈ s} := by
  rw [nu, Measure.map_apply measurable_snd hs]; rfl

theorem nu_prob (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [hμ : ∀ j, IsProbabilityMeasure (μ j)]
    (j : Fin (n + 1)) : IsProbabilityMeasure (nu μ j) :=
  Measure.isProbabilityMeasure_map measurable_snd.aemeasurable

section
variable (μ : Fin (n + 1) → Measure (ℝ × ℝ)) [hμ : ∀ j, IsProbabilityMeasure (μ j)]

theorem bidCDF_eq (j : Fin (n + 1)) : bidCDF μ j = cdf (nu μ j) := by
  haveI := nu_prob μ j
  funext t
  rw [cdf_eq_real, measureReal_def, nu_apply _ _ _ measurableSet_Iic]; rfl

theorem bidCDF_mono (j : Fin (n + 1)) : Monotone (bidCDF μ j) := by
  rw [bidCDF_eq]; exact (cdf _).mono

theorem bidCDF_nonneg (j : Fin (n + 1)) (t : ℝ) : 0 ≤ bidCDF μ j t := by
  rw [bidCDF_eq]; exact cdf_nonneg _ _

theorem bidCDF_le_one (j : Fin (n + 1)) (t : ℝ) : bidCDF μ j t ≤ 1 := by
  haveI := nu_prob μ j
  rw [bidCDF_eq]; exact cdf_le_one _ _

theorem bidCDF_rc (j : Fin (n + 1)) (t : ℝ) : ContinuousWithinAt (bidCDF μ j) (Ici t) t := by
  rw [bidCDF_eq]; exact (cdf _).right_continuous t

theorem bidCDF_cont (j : Fin (n + 1)) (t : ℝ) (hna : μ j {p : ℝ × ℝ | p.2 = t} = 0) :
    ContinuousAt (bidCDF μ j) t := by
  haveI := nu_prob μ j
  rw [bidCDF_eq]
  set f := cdf (nu μ j)
  have h1 : f.measure {t} = 0 := by
    rw [measure_cdf, nu_apply _ _ _ (measurableSet_singleton t)]
    simpa using hna
  rw [StieltjesFunction.measure_singleton, ENNReal.ofReal_eq_zero] at h1
  have h2 : Function.leftLim f t ≤ f t := Monotone.leftLim_le f.mono le_rfl
  have h3 : Function.leftLim f t = f t := le_antisymm h2 (by linarith)
  rw [continuousAt_iff_continuous_left_right]
  refine ⟨?_, f.right_continuous t⟩
  rw [← continuousWithinAt_Iio_iff_Iic]
  exact (Monotone.continuousWithinAt_Iio_iff_leftLim_eq f.mono).2 h3

theorem compCDF_nonneg (j : Fin (n + 1)) (t : ℝ) : 0 ≤ compCDF μ j t :=
  Finset.prod_nonneg fun k _ => bidCDF_nonneg μ k t

theorem compCDF_le_one (j : Fin (n + 1)) (t : ℝ) : compCDF μ j t ≤ 1 :=
  Finset.prod_le_one (fun k _ => bidCDF_nonneg μ k t) (fun k _ => bidCDF_le_one μ k t)

theorem compCDF_mono (j : Fin (n + 1)) : Monotone (compCDF μ j) := fun a b hab =>
  Finset.prod_le_prod (fun k _ => bidCDF_nonneg μ k a) (fun k _ => bidCDF_mono μ k hab)

theorem topCDF_nonneg (t : ℝ) : 0 ≤ topCDF μ t :=
  Finset.prod_nonneg fun k _ => bidCDF_nonneg μ k t

theorem topCDF_le_one (t : ℝ) : topCDF μ t ≤ 1 :=
  Finset.prod_le_one (fun k _ => bidCDF_nonneg μ k t) (fun k _ => bidCDF_le_one μ k t)

theorem topCDF_mono : Monotone (topCDF μ) := fun a b hab =>
  Finset.prod_le_prod (fun k _ => bidCDF_nonneg μ k a) (fun k _ => bidCDF_mono μ k hab)

theorem top_eq (j : Fin (n + 1)) (t : ℝ) : topCDF μ t = bidCDF μ j t * compCDF μ j t :=
  (Finset.mul_prod_erase _ _ (Finset.mem_univ j)).symm

theorem compCDF_rc (j : Fin (n + 1)) (t : ℝ) : ContinuousWithinAt (compCDF μ j) (Ici t) t :=
  tendsto_finsetProd _ fun k _ => bidCDF_rc μ k t

theorem compCDF_cont (j : Fin (n + 1)) (t : ℝ)
    (hna : ∀ k, μ k {p : ℝ × ℝ | p.2 = t} = 0) : ContinuousAt (compCDF μ j) t :=
  tendsto_finsetProd _ fun k _ => bidCDF_cont μ k t (hna k)

theorem topCDF_cont (t : ℝ) (hna : ∀ k, μ k {p : ℝ × ℝ | p.2 = t} = 0) :
    ContinuousAt (topCDF μ) t :=
  tendsto_finsetProd _ fun k _ => bidCDF_cont μ k t (hna k)

theorem bid_pos_of_top (t : ℝ) (h : 0 < topCDF μ t) (k : Fin (n + 1)) : 0 < bidCDF μ k t := by
  rcases (bidCDF_nonneg μ k t).lt_or_eq with h1 | h1
  · exact h1
  · exfalso
    have : topCDF μ t = 0 := Finset.prod_eq_zero (Finset.mem_univ k) h1.symm
    linarith

theorem comp_pos_of_top (t : ℝ) (h : 0 < topCDF μ t) (j : Fin (n + 1)) : 0 < compCDF μ j t :=
  Finset.prod_pos fun k _ => bid_pos_of_top μ t h k

theorem top_zero_below (b : ℝ) (hb0 : 0 ≤ b) (hb : b < lowBid μ) : topCDF μ b = 0 := by
  by_contra hne
  have hpos : 0 < topCDF μ b := lt_of_le_of_ne (topCDF_nonneg μ b) (Ne.symm hne)
  have hlt : b < sInf {t : ℝ | 0 < topCDF μ t} := by
    unfold lowBid at hb
    rcases lt_max_iff.mp hb with h | h
    · linarith
    · exact h
  by_cases hbd : BddBelow {t : ℝ | 0 < topCDF μ t}
  · have := csInf_le hbd (show b ∈ {t : ℝ | 0 < topCDF μ t} from hpos)
    linarith
  · rw [Real.sInf_of_not_bddBelow hbd] at hlt
    linarith

theorem lowBid_nonneg : 0 ≤ lowBid μ := le_max_left _ _

/-- constant on null windows -/
theorem const_of_null (k : Fin (n + 1)) (a b : ℝ) (hab : a ≤ b)
    (h0 : μ k {p : ℝ × ℝ | a < p.2 ∧ p.2 ≤ b} = 0) : bidCDF μ k a = bidCDF μ k b := by
  unfold bidCDF
  congr 1
  apply le_antisymm
  · exact measure_mono fun p (hp : p.2 ≤ a) => (show p.2 ≤ b from hp.trans hab)
  · calc μ k {p : ℝ × ℝ | p.2 ≤ b}
        ≤ μ k ({p : ℝ × ℝ | p.2 ≤ a} ∪ {p : ℝ × ℝ | a < p.2 ∧ p.2 ≤ b}) := by
          apply measure_mono; intro p (hp : p.2 ≤ b)
          by_cases h : p.2 ≤ a
          · exact Or.inl h
          · exact Or.inr ⟨lt_of_not_ge h, hp⟩
      _ ≤ μ k {p : ℝ × ℝ | p.2 ≤ a} + μ k {p : ℝ × ℝ | a < p.2 ∧ p.2 ≤ b} := measure_union_le _ _
      _ = μ k {p : ℝ × ℝ | p.2 ≤ a} := by rw [h0, add_zero]

theorem compCDFlt_eq (j : Fin (n + 1)) (a : ℝ) (hna : ∀ k, μ k {p : ℝ × ℝ | p.2 = a} = 0) :
    compCDFlt μ j a = compCDF μ j a := by
  unfold compCDFlt compCDF
  apply Finset.prod_congr rfl
  intro k _
  unfold bidCDFlt bidCDF
  congr 1
  apply le_antisymm
  · exact measure_mono fun p (hp : p.2 < a) => (show p.2 ≤ a from hp.le)
  · calc μ k {p : ℝ × ℝ | p.2 ≤ a}
        ≤ μ k ({p : ℝ × ℝ | p.2 < a} ∪ {p : ℝ × ℝ | p.2 = a}) := by
          apply measure_mono; intro p (hp : p.2 ≤ a)
          rcases hp.lt_or_eq with h | h
          · exact Or.inl h
          · exact Or.inr h
      _ ≤ _ := measure_union_le _ _
      _ = μ k {p : ℝ × ℝ | p.2 < a} := by rw [hna k, add_zero]

/-- a.e. a bid has positive CDF. -/
theorem ae_cdf_pos (j : Fin (n + 1)) : ∀ᵐ p ∂(μ j), 0 < bidCDF μ j p.2 := by
  haveI := nu_prob μ j
  set Z := {t : ℝ | bidCDF μ j t = 0} with hZ
  have hZnull : nu μ j Z = 0 := by
    have hdown : ∀ a b, a ≤ b → b ∈ Z → a ∈ Z := by
      intro a b hab hb
      have := bidCDF_mono μ j hab
      have h0 := bidCDF_nonneg μ j a
      show bidCDF μ j a = 0
      have : bidCDF μ j b = 0 := hb
      linarith
    have hval : ∀ t, nu μ j (Iic t) = ENNReal.ofReal (bidCDF μ j t) := by
      intro t
      rw [bidCDF_eq, cdf_eq_real, measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]
    by_cases hbdd : BddAbove Z
    · rcases Z.eq_empty_or_nonempty with hE | hne
      · rw [hE]; simp
      set c := sSup Z
      by_cases hc : c ∈ Z
      · have hsub : Z ⊆ Iic c := fun t ht => le_csSup hbdd ht
        refine measure_mono_null hsub ?_
        rw [hval]; simp [show bidCDF μ j c = 0 from hc]
      · have hsub : Z ⊆ ⋃ m : ℕ, Iic (c - 1 / ((m : ℝ) + 1)) := by
          intro t ht
          have htc : t ≤ c := le_csSup hbdd ht
          have htc' : t < c := lt_of_le_of_ne htc (fun h => hc (h ▸ ht))
          obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr htc')
          refine mem_iUnion.mpr ⟨m, ?_⟩
          show t ≤ c - 1 / ((m : ℝ) + 1)
          linarith
        refine measure_mono_null hsub (measure_iUnion_null fun m => ?_)
        have hlt : c - 1 / ((m : ℝ) + 1) < c := by
          have : (0:ℝ) < 1 / ((m : ℝ) + 1) := by positivity
          linarith
        obtain ⟨z, hz, hzc⟩ := exists_lt_of_lt_csSup hne hlt
        have : c - 1 / ((m : ℝ) + 1) ∈ Z := hdown _ _ hzc.le hz
        rw [hval, show bidCDF μ j (c - 1 / ((m : ℝ) + 1)) = 0 from this]; simp
    · exfalso
      have hlim : Tendsto (bidCDF μ j) atTop (𝓝 1) := by
        rw [bidCDF_eq]; exact tendsto_cdf_atTop _
      obtain ⟨T, hT⟩ := (hlim.eventually (lt_mem_nhds (show (1:ℝ)/2 < 1 by norm_num))).exists_forall_of_atTop
      apply hbdd
      refine ⟨T, fun t ht => ?_⟩
      by_contra hlt
      push Not at hlt
      have := hT t hlt.le
      have h0 : bidCDF μ j t = 0 := ht
      linarith
  have hZm : MeasurableSet Z := (bidCDF_mono μ j).measurable (measurableSet_singleton 0)
  have hnull : (μ j) {p | p.2 ∈ Z} = 0 := by rw [← nu_apply μ j Z hZm]; exact hZnull
  rw [ae_iff]
  refine measure_mono_null ?_ hnull
  intro p hp
  simp only [mem_setOf_eq, not_lt] at hp
  show bidCDF μ j p.2 = 0
  exact le_antisymm hp (bidCDF_nonneg μ j _)

end

/-! ## Interim winning probabilities -/

section win
variable (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (sel : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (V : ℝ)

theorem sel_le_one (h : FPEq μ sel V) (b : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : sel b j ≤ 1 := by
  rw [← h.sel_sum b]
  exact Finset.single_le_sum (fun k _ => h.sel_nonneg b k) (Finset.mem_univ j)

theorem win_le (h : FPEq μ sel V) (j : Fin (n + 1)) (a : ℝ) (ha : 0 ≤ a) :
    winProb μ sel j a ≤ compCDF μ j a := by
  haveI := h.prob
  haveI : ∀ k, IsProbabilityMeasure ((μ k).map Prod.snd) := nu_prob μ
  unfold winProb
  rw [if_pos ha]
  set S : Set (Fin (n + 1) → ℝ) := Set.pi univ (fun k => if k = j then univ else Iic a) with hS
  have hSm : MeasurableSet S := MeasurableSet.univ_pi fun k => by
    split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_Iic
  have hpt : ∀ bs : Fin (n + 1) → ℝ, sel (Function.update bs j a) j ≤ S.indicator (fun _ => (1:ℝ)) bs := by
    intro bs
    by_cases hb : bs ∈ S
    · rw [indicator_of_mem hb]; exact sel_le_one μ sel V h _ j
    · rw [indicator_of_notMem hb]
      by_contra hc
      push Not at hc
      apply hb
      intro k _
      by_cases hk : k = j
      · simp [hk]
      · simp only [hk, if_false, mem_Iic]
        have := h.sel_highest _ j hc k
        simpa [Function.update_of_ne hk] using this
  have hint := integral_mono_of_nonneg (μ := Measure.pi fun k => (μ k).map Prod.snd)
    (Eventually.of_forall fun bs => h.sel_nonneg _ j)
    ((integrable_const (1:ℝ)).indicator hSm) (Eventually.of_forall hpt)
  refine hint.trans (le_of_eq ?_)
  rw [integral_indicator_const _ hSm, smul_eq_mul, mul_one, measureReal_def, Measure.pi_pi,
    ENNReal.toReal_prod]
  unfold compCDF
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [if_true, measure_univ, ENNReal.toReal_one, one_mul]
  apply Finset.prod_congr rfl
  intro k hk
  rw [if_neg (Finset.ne_of_mem_erase hk)]
  unfold bidCDF
  rw [Measure.map_apply measurable_snd measurableSet_Iic]; rfl

theorem win_ge (h : FPEq μ sel V) (j : Fin (n + 1)) (a : ℝ) (ha : 0 ≤ a) :
    compCDFlt μ j a ≤ winProb μ sel j a := by
  haveI := h.prob
  haveI : ∀ k, IsProbabilityMeasure ((μ k).map Prod.snd) := nu_prob μ
  unfold winProb
  rw [if_pos ha]
  set S : Set (Fin (n + 1) → ℝ) := Set.pi univ (fun k => if k = j then univ else Iio a) with hS
  have hSm : MeasurableSet S := MeasurableSet.univ_pi fun k => by
    split_ifs
    · exact MeasurableSet.univ
    · exact measurableSet_Iio
  have hpt : ∀ bs : Fin (n + 1) → ℝ, S.indicator (fun _ => (1:ℝ)) bs ≤ sel (Function.update bs j a) j := by
    intro bs
    by_cases hb : bs ∈ S
    · rw [indicator_of_mem hb]
      have hzero : ∀ i, i ≠ j → sel (Function.update bs j a) i = 0 := by
        intro i hi
        by_contra hc
        have hp : 0 < sel (Function.update bs j a) i := lt_of_le_of_ne (h.sel_nonneg _ i) (Ne.symm hc)
        have h1 := h.sel_highest _ i hp j
        have h2 := hb i (mem_univ i)
        simp only [hi, if_false, mem_Iio] at h2
        simp [Function.update_of_ne hi] at h1
        linarith
      have hs := h.sel_sum (Function.update bs j a)
      rw [Finset.sum_eq_single j (fun i _ hi => hzero i hi) (by simp)] at hs
      rw [hs]
    · rw [indicator_of_notMem hb]; exact h.sel_nonneg _ j
  have hmeas : Measurable fun bs : Fin (n + 1) → ℝ => sel (Function.update bs j a) j :=
    (h.sel_meas j).comp measurable_update_left
  have hintg : Integrable (fun bs : Fin (n + 1) → ℝ => sel (Function.update bs j a) j)
      (Measure.pi fun k => (μ k).map Prod.snd) := by
    refine Integrable.of_bound hmeas.aestronglyMeasurable 1 (Eventually.of_forall fun bs => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h.sel_nonneg _ j)]
    exact sel_le_one μ sel V h _ j
  have hint := integral_mono ((integrable_const (1:ℝ)).indicator hSm) hintg hpt
  refine le_trans (le_of_eq ?_) hint
  rw [integral_indicator_const _ hSm, smul_eq_mul, mul_one, measureReal_def, Measure.pi_pi,
    ENNReal.toReal_prod]
  unfold compCDFlt
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j)]
  simp only [if_true, measure_univ, ENNReal.toReal_one, one_mul]
  symm
  apply Finset.prod_congr rfl
  intro k hk
  rw [if_neg (Finset.ne_of_mem_erase hk)]
  unfold bidCDFlt
  rw [Measure.map_apply measurable_snd measurableSet_Iio]; rfl

theorem win_neg (j : Fin (n + 1)) (a : ℝ) (ha : a < 0) : winProb μ sel j a = 0 := by
  unfold winProb; rw [if_neg (not_le.mpr ha)]

theorem win_nonneg (h : FPEq μ sel V) (j : Fin (n + 1)) (a : ℝ) : 0 ≤ winProb μ sel j a := by
  unfold winProb
  split_ifs
  · exact integral_nonneg fun bs => h.sel_nonneg _ j
  · exact le_rfl

theorem win_le' (h : FPEq μ sel V) (j : Fin (n + 1)) (a : ℝ) : winProb μ sel j a ≤ compCDF μ j a := by
  haveI := h.prob
  by_cases ha : 0 ≤ a
  · exact win_le μ sel V h j a ha
  · rw [win_neg μ sel j a (not_le.mp ha)]; exact compCDF_nonneg μ j a

theorem win_eq (h : FPEq μ sel V) (hna : ∀ j t, lowBid μ < t → μ j {p : ℝ × ℝ | p.2 = t} = 0)
    (j : Fin (n + 1)) (a : ℝ) (ha : lowBid μ < a) : winProb μ sel j a = compCDF μ j a := by
  haveI := h.prob
  have ha0 : 0 ≤ a := (lowBid_nonneg μ).trans ha.le
  apply le_antisymm (win_le μ sel V h j a ha0)
  rw [← compCDFlt_eq μ j a (fun k => hna k a ha)]
  exact win_ge μ sel V h j a ha0

end win

end RCAux

namespace RCAux

open JLPot

/-- `t` is in the support of bidder `j`'s bid distribution. -/
def act {n : ℕ} (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (j : Fin (n + 1)) (t : ℝ) : Prop :=
  ∀ δ > 0, 0 < μ j {p : ℝ × ℝ | t - δ < p.2 ∧ p.2 < t + δ}

section struct
variable {n : ℕ} (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (sel : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
  (V : ℝ) (h : FPEq μ sel V) (hpos : ∀ t, lowBid μ < t → 0 < topCDF μ t)
  (hna : ∀ j t, lowBid μ < t → μ j {p : ℝ × ℝ | p.2 = t} = 0)
include h hpos hna

/-- Limit types (S4). -/
theorem S4 (j : Fin (n + 1)) (t : ℝ) (ht : lowBid μ < t) (hact : act μ j t) :
    ∃ v, t < v ∧ ∀ s, lowBid μ < s → (v - s) * compCDF μ j s ≤ (v - t) * compCDF μ j t := by
  haveI := h.prob
  set g := lowBid μ with hg
  set d := t - g with hd
  have hd0 : 0 < d := by rw [hd]; linarith
  set a₀ := g + d / 4 with ha₀
  have ha₀g : g < a₀ := by rw [ha₀]; linarith
  have hGa₀ : 0 < compCDF μ j a₀ := comp_pos_of_top μ a₀ (hpos a₀ ha₀g) j
  have hex : ∀ m : ℕ, ∃ p : ℝ × ℝ,
      (t - min (1 / ((m : ℝ) + 1)) (d / 2) < p.2 ∧ p.2 < t + min (1 / ((m : ℝ) + 1)) (d / 2)) ∧
      (0 ≤ p.1 ∧ p.1 ≤ V ∧ p.2 ≤ p.1 ∧
        ∀ a, (p.1 - a) * winProb μ sel j a ≤ (p.1 - p.2) * winProb μ sel j p.2) := by
    intro m
    by_contra hc
    have hδ : 0 < min (1 / ((m : ℝ) + 1)) (d / 2) := lt_min (by positivity) (by linarith)
    have h1 := hact _ hδ
    have h2 := ae_iff.mp (h.good j)
    have : μ j {p : ℝ × ℝ | t - min (1 / ((m : ℝ) + 1)) (d / 2) < p.2 ∧
        p.2 < t + min (1 / ((m : ℝ) + 1)) (d / 2)} = 0 := by
      refine measure_mono_null ?_ h2
      intro p hp hgood
      exact hc ⟨p, hp, hgood⟩
    rw [this] at h1; exact lt_irrefl _ h1
  choose p hpw hpg using hex
  set v : ℕ → ℝ := fun m => (p m).1 with hv
  set b : ℕ → ℝ := fun m => (p m).2 with hb
  have hbg : ∀ m, g + d / 2 < b m := by
    intro m
    have := (hpw m).1
    have : min (1 / ((m : ℝ) + 1)) (d / 2) ≤ d / 2 := min_le_right _ _
    show g + d / 2 < (p m).2
    linarith
  have hbt : Tendsto b atTop (𝓝 t) := by
    have hl : Tendsto (fun m : ℕ => t - 1 / ((m : ℝ) + 1)) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => t) atTop (𝓝 t)).sub tendsto_one_div_add_atTop_nhds_zero_nat
    have hu : Tendsto (fun m : ℕ => t + 1 / ((m : ℝ) + 1)) atTop (𝓝 t) := by
      simpa using (tendsto_const_nhds : Tendsto (fun _ : ℕ => t) atTop (𝓝 t)).add tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl hu (fun m => ?_) (fun m => ?_)
    · have := (hpw m).1
      have : min (1 / ((m : ℝ) + 1)) (d / 2) ≤ 1 / ((m : ℝ) + 1) := min_le_left _ _
      show t - 1 / ((m : ℝ) + 1) ≤ (p m).2; linarith
    · have := (hpw m).2
      have : min (1 / ((m : ℝ) + 1)) (d / 2) ≤ 1 / ((m : ℝ) + 1) := min_le_left _ _
      show (p m).2 ≤ t + 1 / ((m : ℝ) + 1); linarith
  have hopt : ∀ m s, g < s → (v m - s) * compCDF μ j s ≤ (v m - b m) * compCDF μ j (b m) := by
    intro m s hs
    have := (hpg m).2.2.2 s
    rw [win_eq μ sel V h hna j s hs, win_eq μ sel V h hna j (p m).2 (by linarith [hbg m])] at this
    exact this
  have hgap : ∀ m, d / 4 * compCDF μ j a₀ ≤ v m - b m := by
    intro m
    have h1 := hopt m a₀ ha₀g
    have h2 : b m ≤ v m := (hpg m).2.2.1
    have h3 := compCDF_le_one μ j (b m)
    have h4 := compCDF_nonneg μ j (b m)
    have h5 : d / 4 ≤ v m - a₀ := by have := hbg m; rw [ha₀]; linarith
    have h6 : (v m - b m) * compCDF μ j (b m) ≤ v m - b m := by nlinarith
    nlinarith
  have hvI : ∀ m, v m ∈ Icc 0 V := fun m => ⟨(hpg m).1, (hpg m).2.1⟩
  obtain ⟨vs, -, φ, hφ, hlim⟩ := tendsto_subseq_of_bounded (Metric.isBounded_Icc (0:ℝ) V) hvI
  have hbφ : Tendsto (b ∘ φ) atTop (𝓝 t) := hbt.comp hφ.tendsto_atTop
  have hGc : ContinuousAt (compCDF μ j) t := compCDF_cont μ j t (fun k => hna k t ht)
  refine ⟨vs, ?_, fun s hs => ?_⟩
  · have hlim2 : Tendsto (fun m => (v ∘ φ) m - (b ∘ φ) m) atTop (𝓝 (vs - t)) := hlim.sub hbφ
    have : d / 4 * compCDF μ j a₀ ≤ vs - t :=
      ge_of_tendsto hlim2 (Eventually.of_forall fun m => hgap (φ m))
    have : 0 < d / 4 * compCDF μ j a₀ := by positivity
    linarith
  · have hL : Tendsto (fun m => ((v ∘ φ) m - s) * compCDF μ j s) atTop
        (𝓝 ((vs - s) * compCDF μ j s)) := (hlim.sub_const s).mul_const _
    have hR : Tendsto (fun m => ((v ∘ φ) m - (b ∘ φ) m) * compCDF μ j ((b ∘ φ) m)) atTop
        (𝓝 ((vs - t) * compCDF μ j t)) := (hlim.sub hbφ).mul (hGc.tendsto.comp hbφ)
    exact le_of_tendsto_of_tendsto' hL hR (fun m => hopt (φ m) s hs)

/-- Uniform window on which inactive bidders have constant CDFs. -/
theorem window (t : ℝ) (ht : lowBid μ < t) : ∃ δ0 > 0, δ0 ≤ t - lowBid μ ∧
    ∀ k, ¬ act μ k t → ∀ s, |s - t| < δ0 → bidCDF μ k s = bidCDF μ k t := by
  haveI := h.prob
  have : ∀ k, ∃ δ > 0, ¬ act μ k t → μ k {p : ℝ × ℝ | t - δ < p.2 ∧ p.2 < t + δ} = 0 := by
    intro k
    by_cases hk : act μ k t
    · exact ⟨1, one_pos, fun h' => absurd hk h'⟩
    · have hk' := hk
      unfold act at hk'
      push Not at hk'
      obtain ⟨δ, hδ, h0⟩ := hk'
      exact ⟨δ, hδ, fun _ => nonpos_iff_eq_zero.mp h0⟩
  choose δf hδpos hδf using this
  set δ0 := min (t - lowBid μ) (Finset.univ.inf' Finset.univ_nonempty δf) with hδ0
  have hδ0pos : 0 < δ0 := lt_min (by linarith) ((Finset.lt_inf'_iff _).2 fun k _ => hδpos k)
  have hδ0k : ∀ k, δ0 ≤ δf k := fun k => (min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_univ k))
  refine ⟨δ0, hδ0pos, min_le_left _ _, fun k hk s hs => ?_⟩
  have hnull := hδf k hk
  have hk0 := hδ0k k
  rw [abs_lt] at hs
  rcases le_or_gt s t with hst | hst
  · apply const_of_null μ k s t hst
    refine measure_mono_null ?_ hnull
    intro q hq
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩
  · symm
    apply const_of_null μ k t s hst.le
    refine measure_mono_null ?_ hnull
    intro q hq
    exact ⟨by linarith [hq.1], by linarith [hq.2]⟩

/-- Local maxima of `1/F - m·id` are locally constant. -/
theorem locR (t : ℝ) (ht : lowBid μ < t) (m : ℝ)
    (hm : ∀ᶠ s in 𝓝 t, 1 / topCDF μ s - m * s ≤ 1 / topCDF μ t - m * t) :
    ∀ᶠ s in 𝓝 t, 1 / topCDF μ s - m * s = 1 / topCDF μ t - m * t := by
  classical
  haveI := h.prob
  set g := lowBid μ with hg
  obtain ⟨δ0, hδ0, hδ0g, hconst⟩ := window μ sel V h hpos hna t ht
  obtain ⟨ε, hε, hεm⟩ := Metric.eventually_nhds_iff.mp hm
  have hFt : 0 < topCDF μ t := hpos t ht
  set A := Finset.univ.filter (fun k => act μ k t) with hA
  have hnotA : ∀ k, k ∉ A → ¬ act μ k t := fun k hk hc => hk (by simp [hA, hc])
  have hinA : ∀ k, k ∈ A → act μ k t := fun k hk => by simpa [hA] using hk
  rcases Nat.lt_or_ge A.card 2 with hcard | hcard
  · interval_cases hc : A.card
    · -- no active bidder: F locally constant
      have hAe : A = ∅ := Finset.card_eq_zero.mp hc
      have hall : ∀ k, ¬ act μ k t := fun k => hnotA k (by simp [hAe])
      have hFc : ∀ s, |s - t| < δ0 → topCDF μ s = topCDF μ t := fun s hs =>
        Finset.prod_congr rfl fun k _ => hconst k (hall k) s hs
      set e := min ε δ0 / 2 with he
      have he0 : 0 < e := by positivity
      have heε : e < ε := by have := min_le_left ε δ0; rw [he]; linarith
      have heδ : e < δ0 := by have := min_le_right ε δ0; rw [he]; linarith
      have h1 := hεm (show dist (t + e) t < ε by rw [Real.dist_eq]; simp [abs_of_pos he0, heε])
      have h2 := hεm (show dist (t - e) t < ε by
        rw [Real.dist_eq]; simp [abs_of_pos he0, heε])
      rw [hFc (t + e) (by simp [abs_of_pos he0, heδ])] at h1
      rw [hFc (t - e) (by simp [abs_of_pos he0, heδ])] at h2
      have hm0 : m = 0 := by nlinarith
      filter_upwards [Metric.ball_mem_nhds t hδ0] with s hs
      rw [Metric.mem_ball, Real.dist_eq] at hs
      rw [hFc s hs, hm0]; simp
    · -- one active bidder: contradiction
      exfalso
      obtain ⟨j, hj⟩ := Finset.card_eq_one.mp hc
      have hjact : act μ j t := hinA j (by simp [hj])
      obtain ⟨v, hvt, hv⟩ := S4 μ sel V h hpos hna j t ht hjact
      have hGc : ∀ s, |s - t| < δ0 → compCDF μ j s = compCDF μ j t := by
        intro s hs
        apply Finset.prod_congr rfl
        intro k hk
        exact hconst k (hnotA k (by rw [hj]; simpa using Finset.ne_of_mem_erase hk)) s hs
      set s := t - δ0 / 2
      have hs1 : |s - t| < δ0 := by
        simp only [s]; rw [show t - δ0 / 2 - t = -(δ0 / 2) by ring, abs_neg, abs_of_pos (by linarith)]
        linarith
      have hsg : g < s := by simp only [s]; linarith
      have := hv s hsg
      rw [hGc s hs1] at this
      have hG : 0 < compCDF μ j t := comp_pos_of_top μ t hFt j
      have : (v - s) ≤ (v - t) := le_of_mul_le_mul_right this hG
      simp only [s] at this; linarith
  · exfalso
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    have hv0 : ∀ k, ∃ v : ℝ, act μ k t →
        (t < v ∧ ∀ s, g < s → (v - s) * compCDF μ k s ≤ (v - t) * compCDF μ k t) := by
      intro k
      by_cases hk : act μ k t
      · obtain ⟨v, hv1, hv2⟩ := S4 μ sel V h hpos hna k t ht hk
        exact ⟨v, fun _ => ⟨hv1, hv2⟩⟩
      · exact ⟨0, fun h' => absurd h' hk⟩
    choose vf hvf using hv0
    set z : Fin (n + 1) → ℝ := fun k => 1 / (vf k - t) with hz
    set N : ℝ → ℝ := fun s => ∏ k ∈ Finset.univ.filter (fun k => ¬ act μ k t), bidCDF μ k s with hN
    have hNc : ∀ s, |s - t| < δ0 → N s = N t := fun s hs =>
      Finset.prod_congr rfl fun k hk => hconst k (by simpa using hk) s hs
    have hNt : 0 < N t := Finset.prod_pos fun k _ => bid_pos_of_top μ t hFt k
    have hid : ∀ s, 0 < topCDF μ s →
        ∏ k ∈ A, compCDF μ k s = topCDF μ s ^ (A.card - 1) * N s := by
      intro s hs
      have e1 : (∏ k ∈ A, bidCDF μ k s) * (∏ k ∈ A, compCDF μ k s) = topCDF μ s ^ A.card := by
        rw [← Finset.prod_mul_distrib, Finset.prod_congr rfl (fun k _ => (top_eq μ k s).symm)]
        simp
      have e2 : (∏ k ∈ A, bidCDF μ k s) * N s = topCDF μ s := by
        rw [hA, hN]
        exact Finset.prod_filter_mul_prod_filter_not Finset.univ (fun k => act μ k t) _
      have e3 : topCDF μ s ^ A.card = topCDF μ s ^ (A.card - 1) * topCDF μ s := by
        rw [← pow_succ]; congr 1; omega
      have : (∏ k ∈ A, compCDF μ k s) * topCDF μ s =
          topCDF μ s ^ (A.card - 1) * N s * topCDF μ s := by
        calc (∏ k ∈ A, compCDF μ k s) * topCDF μ s
            = (∏ k ∈ A, compCDF μ k s) * ((∏ k ∈ A, bidCDF μ k s) * N s) := by rw [e2]
          _ = ((∏ k ∈ A, bidCDF μ k s) * (∏ k ∈ A, compCDF μ k s)) * N s := by ring
          _ = _ := by rw [e1, e3]; ring
      exact mul_right_cancel₀ hs.ne' this
    set δ1 := min (min δ0 ε) (A.inf' hAne (fun k => vf k - t)) with hδ1
    have hδ1pos : 0 < δ1 := by
      refine lt_min (lt_min hδ0 hε) ((Finset.lt_inf'_iff _).2 fun k hk => ?_)
      linarith [(hvf k (hinA k hk)).1]
    have hδ1δ0 : δ1 ≤ δ0 := (min_le_left _ _).trans (min_le_left _ _)
    have hδ1ε : δ1 ≤ ε := (min_le_left _ _).trans (min_le_right _ _)
    have hδ1v : ∀ k ∈ A, δ1 ≤ vf k - t := fun k hk => (min_le_right _ _).trans (Finset.inf'_le _ hk)
    set w := -m * topCDF μ t with hw
    -- basic estimates at s = t + x
    have hGs : ∀ x, |x| < δ1 → ∀ k ∈ A,
        compCDF μ k (t + x) * (1 - x * z k) ≤ compCDF μ k t := by
      intro x hx k hk
      have hvk := hvf k (hinA k hk)
      have hvt : 0 < vf k - t := by linarith [hvk.1]
      have hs : g < t + x := by
        have := (abs_lt.mp hx).1; linarith
      have h1 := hvk.2 (t + x) hs
      have e : 1 - x * z k = (vf k - (t + x)) / (vf k - t) := by
        simp only [hz]; field_simp; ring
      rw [e, mul_div_assoc', div_le_iff₀ hvt]
      linarith
    have hFs : ∀ x, |x| < δ1 → topCDF μ t ≤ topCDF μ (t + x) * (1 - x * w) := by
      intro x hx
      have hs : g < t + x := by
        have := (abs_lt.mp hx).1; linarith
      have hFs0 := hpos _ hs
      have h1 := hεm (show dist (t + x) t < ε by
        rw [Real.dist_eq]; simp only [add_sub_cancel_left]; linarith)
      have h2 : 1 / topCDF μ (t + x) ≤ 1 / topCDF μ t + m * x := by linarith
      rw [div_le_iff₀ hFs0] at h2
      have h3 : 1 ≤ (1 / topCDF μ t + m * x) * topCDF μ (t + x) := h2
      have h4 : topCDF μ t * 1 ≤ topCDF μ t * ((1 / topCDF μ t + m * x) * topCDF μ (t + x)) :=
        mul_le_mul_of_nonneg_left h3 hFt.le
      have e : topCDF μ t * ((1 / topCDF μ t + m * x) * topCDF μ (t + x)) =
          topCDF μ (t + x) * (1 - x * w) := by
        rw [hw]; field_simp; ring
      linarith
    have hzpos : ∀ k ∈ A, 0 < z k := fun k hk => by
      have := (hvf k (hinA k hk)).1
      simp only [hz]; apply div_pos one_pos; linarith
    have hzw : ∀ k ∈ A, z k ≤ w := by
      intro k hk
      set x := -(δ1 / 2) with hx
      have hxa : |x| < δ1 := by
        rw [hx, abs_neg, abs_of_pos (by linarith)]; linarith
      have hx0 : x < 0 := by rw [hx]; linarith
      have hs : g < t + x := by
        have := (abs_lt.mp hxa).1; linarith
      have hFs0 := hpos _ hs
      have hB := bidCDF_mono μ k (show t + x ≤ t by linarith)
      have h1 := hGs x hxa k hk
      have h2 := hFs x hxa
      have hzk := hzpos k hk
      have hpz : 0 ≤ 1 - x * z k := by nlinarith
      have hG0 := compCDF_nonneg μ k (t + x)
      have hB0 := bidCDF_nonneg μ k (t + x)
      have hBt0 := bidCDF_nonneg μ k t
      have e1 := top_eq μ k (t + x)
      have e2 := top_eq μ k t
      have h3 : topCDF μ (t + x) * (1 - x * z k) ≤ topCDF μ t := by
        rw [e1, e2]
        calc bidCDF μ k (t + x) * compCDF μ k (t + x) * (1 - x * z k)
            ≤ bidCDF μ k t * compCDF μ k (t + x) * (1 - x * z k) := by
              apply mul_le_mul_of_nonneg_right _ hpz
              exact mul_le_mul_of_nonneg_right hB hG0
          _ = bidCDF μ k t * (compCDF μ k (t + x) * (1 - x * z k)) := by ring
          _ ≤ bidCDF μ k t * compCDF μ k t := mul_le_mul_of_nonneg_left h1 hBt0
      have h4 : topCDF μ (t + x) * (1 - x * z k) ≤ topCDF μ (t + x) * (1 - x * w) := h3.trans h2
      have h5 : 1 - x * z k ≤ 1 - x * w := le_of_mul_le_mul_left h4 hFs0
      nlinarith
    refine al A hcard z w hzpos hzw δ1 hδ1pos (fun x hx => ?_)
    have hs : g < t + x := by
      have := (abs_lt.mp hx).1; linarith
    have hFs0 := hpos _ hs
    have hx0 : |t + x - t| < δ0 := by simp only [add_sub_cancel_left]; linarith
    have hprod : (∏ k ∈ A, compCDF μ k (t + x)) * ∏ k ∈ A, (1 - x * z k) ≤
        ∏ k ∈ A, compCDF μ k t := by
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_le_prod
      · intro k hk
        apply mul_nonneg (compCDF_nonneg μ k _)
        have := hδ1v k hk
        have hvt : 0 < vf k - t := by linarith [(hvf k (hinA k hk)).1]
        have : x * z k < 1 := by
          simp only [hz]
          rw [mul_one_div, div_lt_one hvt]
          linarith [le_abs_self x]
        linarith
      · intro k hk; exact hGs x hx k hk
    rw [hid _ hFs0, hid _ hFt, hNc _ hx0] at hprod
    have h2 := hFs x hx
    have hk1 : topCDF μ t ^ (A.card - 1) ≤ (topCDF μ (t + x) * (1 - x * w)) ^ (A.card - 1) :=
      pow_le_pow_left₀ hFt.le h2 _
    rw [mul_pow] at hk1
    have hFk : 0 < topCDF μ (t + x) ^ (A.card - 1) := pow_pos hFs0 _
    have h3 : topCDF μ (t + x) ^ (A.card - 1) * N t * ∏ k ∈ A, (1 - x * z k) ≤
        topCDF μ (t + x) ^ (A.card - 1) * N t * (1 - x * w) ^ (A.card - 1) := by
      calc _ ≤ topCDF μ t ^ (A.card - 1) * N t := hprod
        _ = N t * topCDF μ t ^ (A.card - 1) := by ring
        _ ≤ N t * (topCDF μ (t + x) ^ (A.card - 1) * (1 - x * w) ^ (A.card - 1)) :=
          mul_le_mul_of_nonneg_left hk1 hNt.le
        _ = _ := by ring
    exact le_of_mul_le_mul_left h3 (mul_pos hFk hNt)

/-- Local maxima of `1/G_j - m·id` are locally constant. -/
theorem locG (j : Fin (n + 1)) (t : ℝ) (ht : lowBid μ < t) (m : ℝ)
    (hm : ∀ᶠ s in 𝓝 t, 1 / compCDF μ j s - m * s ≤ 1 / compCDF μ j t - m * t) :
    ∀ᶠ s in 𝓝 t, 1 / compCDF μ j s - m * s = 1 / compCDF μ j t - m * t := by
  haveI := h.prob
  set g := lowBid μ with hg
  have hFt : 0 < topCDF μ t := hpos t ht
  have hGt : 0 < compCDF μ j t := comp_pos_of_top μ t hFt j
  by_cases hact : act μ j t
  · obtain ⟨v, hvt, hv⟩ := S4 μ sel V h hpos hna j t ht hact
    obtain ⟨ε, hε, hεm⟩ := Metric.eventually_nhds_iff.mp hm
    set δ := min (min ε (t - g)) (v - t) with hδ
    have hδpos : 0 < δ := lt_min (lt_min hε (by linarith)) (by linarith)
    set Rt := 1 / compCDF μ j t with hRt
    set z := 1 / (v - t) with hz
    -- lower and upper bounds near t
    have hlow : ∀ s, |s - t| < δ → Rt - Rt * z * (s - t) ≤ 1 / compCDF μ j s := by
      intro s hs
      have hs' := abs_lt.mp hs
      have hsg : g < s := by
        have : δ ≤ t - g := (min_le_left _ _).trans (min_le_right _ _); linarith
      have hsv : s < v := by have : δ ≤ v - t := min_le_right _ _; linarith
      have hGs : 0 < compCDF μ j s := comp_pos_of_top μ s (hpos s hsg) j
      have h1 := hv s hsg
      have hvt' : v - t ≠ 0 := (sub_pos.mpr hvt).ne'
      have e : Rt - Rt * z * (s - t) = (v - s) / ((v - t) * compCDF μ j t) := by
        simp only [hRt, hz]; field_simp; ring
      rw [e, div_le_div_iff₀ (mul_pos (by linarith) hGt) hGs]
      linarith
    have hup : ∀ s, |s - t| < δ → 1 / compCDF μ j s ≤ Rt + m * (s - t) := by
      intro s hs
      have := hεm (show dist s t < ε by
        rw [Real.dist_eq]; have : δ ≤ ε := (min_le_left _ _).trans (min_le_left _ _); linarith)
      linarith
    set e := δ / 2 with he
    have he0 : 0 < e := by positivity
    have heδ : |t + e - t| < δ := by
      rw [show t + e - t = e by ring, abs_of_pos he0]; linarith
    have heδ' : |t - e - t| < δ := by
      rw [show t - e - t = -e by ring, abs_neg, abs_of_pos he0]; linarith
    have h1 := (hlow _ heδ).trans (hup _ heδ)
    have h2 := (hlow _ heδ').trans (hup _ heδ')
    have hm0 : m = -(Rt * z) := by
      have a1 : -(Rt * z) * e ≤ m * e := by nlinarith
      have a2 : m * e ≤ -(Rt * z) * e := by nlinarith
      have := le_antisymm (le_of_mul_le_mul_right a1 he0) (le_of_mul_le_mul_right a2 he0)
      linarith
    filter_upwards [Metric.ball_mem_nhds t hδpos] with s hs
    rw [Metric.mem_ball, Real.dist_eq] at hs
    have a := hlow s hs
    have b := hup s hs
    rw [hm0] at b ⊢
    have : 1 / compCDF μ j s = Rt + -(Rt * z) * (s - t) := by linarith
    rw [this]; ring
  · obtain ⟨δ0, hδ0, hδ0g, hconst⟩ := window μ sel V h hpos hna t ht
    have hBc := hconst j hact
    set c := bidCDF μ j t with hc
    have hc0 : 0 < c := bid_pos_of_top μ t hFt j
    have heq : ∀ s, |s - t| < δ0 → 1 / compCDF μ j s = c * (1 / topCDF μ s) := by
      intro s hs
      rw [top_eq μ j s, hBc s hs]
      have hs' := abs_lt.mp hs
      have hsg : lowBid μ < s := by linarith
      have hGs : 0 < compCDF μ j s := comp_pos_of_top μ s (hpos s hsg) j
      field_simp
    have hball : ∀ᶠ s in 𝓝 t, |s - t| < δ0 := by
      filter_upwards [Metric.ball_mem_nhds t hδ0] with s hs
      rwa [Metric.mem_ball, Real.dist_eq] at hs
    have ht0 : |t - t| < δ0 := by simp [hδ0]
    have hm' : ∀ᶠ s in 𝓝 t, 1 / topCDF μ s - (m / c) * s ≤ 1 / topCDF μ t - (m / c) * t := by
      filter_upwards [hm, hball] with s hs1 hs2
      rw [heq s hs2, heq t ht0] at hs1
      have : c * (1 / topCDF μ s - (m / c) * s) ≤ c * (1 / topCDF μ t - (m / c) * t) := by
        have e1 : c * (1 / topCDF μ s - (m / c) * s) = c * (1 / topCDF μ s) - m * s := by
          field_simp
        have e2 : c * (1 / topCDF μ t - (m / c) * t) = c * (1 / topCDF μ t) - m * t := by
          field_simp
        rw [e1, e2]; exact hs1
      exact le_of_mul_le_mul_left this hc0
    have hR := locR μ sel V h hpos hna t ht (m / c) hm'
    filter_upwards [hR, hball] with s hs1 hs2
    rw [heq s hs2, heq t ht0]
    have e1 : c * (1 / topCDF μ s) - m * s = c * (1 / topCDF μ s - (m / c) * s) := by field_simp
    have e2 : c * (1 / topCDF μ t) - m * t = c * (1 / topCDF μ t - (m / c) * t) := by field_simp
    rw [e1, e2, hs1]

theorem contR : ContinuousOn (fun s => 1 / topCDF μ s) (Ioi (lowBid μ)) := by
  haveI := h.prob
  intro s hs
  exact (continuousAt_const.div (topCDF_cont μ s (fun k => hna k s hs))
    (hpos s hs).ne').continuousWithinAt

theorem contG (j : Fin (n + 1)) : ContinuousOn (fun s => 1 / compCDF μ j s) (Ioi (lowBid μ)) := by
  haveI := h.prob
  intro s hs
  exact (continuousAt_const.div (compCDF_cont μ j s (fun k => hna k s hs))
    (comp_pos_of_top μ s (hpos s hs) j).ne').continuousWithinAt

theorem convR : ConvexOn ℝ (Ioi (lowBid μ)) (fun s => 1 / topCDF μ s) :=
  conv_of_locmax _ _ (contR μ sel V h hpos hna)
    (fun t ht m hm => locR μ sel V h hpos hna t ht m hm)

theorem convG (j : Fin (n + 1)) : ConvexOn ℝ (Ioi (lowBid μ)) (fun s => 1 / compCDF μ j s) :=
  conv_of_locmax _ _ (contG μ sel V h hpos hna j)
    (fun t ht m hm => locG μ sel V h hpos hna j t ht m hm)

end struct

end RCAux

namespace RCAux

open JLPot

theorem lip_congr {s : Set ℝ} {f g : ℝ → ℝ} {K : NNReal} (hf : LipschitzOnWith K f s)
    (hfg : ∀ x ∈ s, f x = g x) : LipschitzOnWith K g s := by
  intro x hx y hy
  rw [← hfg x hx, ← hfg y hy]
  exact hf hx hy

theorem conv_three {g : ℝ} {f : ℝ → ℝ} (hf : ConvexOn ℝ (Ioi g) f) {s t₁ t₂ : ℝ} (hs : g < s)
    (h1 : s < t₁) (h2 : t₁ < t₂) :
    (t₂ - s) * f t₁ ≤ (t₂ - t₁) * f s + (t₁ - s) * f t₂ := by
  have hts : 0 < t₂ - s := by linarith
  have ha : 0 ≤ (t₂ - t₁) / (t₂ - s) := div_nonneg (by linarith) hts.le
  have hb : 0 ≤ (t₁ - s) / (t₂ - s) := div_nonneg (by linarith) hts.le
  have hab : (t₂ - t₁) / (t₂ - s) + (t₁ - s) / (t₂ - s) = 1 := by field_simp; ring
  have := hf.2 (show s ∈ Ioi g from hs) (show t₂ ∈ Ioi g from by simp only [mem_Ioi]; linarith)
    ha hb hab
  have hne : t₂ - s ≠ 0 := hts.ne'
  have e : ((t₂ - t₁) / (t₂ - s)) • s + ((t₁ - s) / (t₂ - s)) • t₂ = t₁ := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [e, smul_eq_mul, smul_eq_mul] at this
  have := mul_le_mul_of_nonneg_left this hts.le
  have e2 : (t₂ - s) * ((t₂ - t₁) / (t₂ - s) * f s + (t₁ - s) / (t₂ - s) * f t₂) =
      (t₂ - t₁) * f s + (t₁ - s) * f t₂ := by field_simp
  linarith

section fin
variable {n : ℕ} (μ : Fin (n + 1) → Measure (ℝ × ℝ)) (sel : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ)
  (V : ℝ) (h : FPEq μ sel V) (hpos : ∀ t, lowBid μ < t → 0 < topCDF μ t)
  (hna : ∀ j t, lowBid μ < t → μ j {p : ℝ × ℝ | p.2 = t} = 0)
include h hpos hna

theorem lipB (j : Fin (n + 1)) (a b : ℝ) (ha : lowBid μ < a) :
    ∃ K : NNReal, LipschitzOnWith K (bidCDF μ j) (Icc a b) := by
  haveI := h.prob
  have hsub : Icc a b ⊆ Ioi (lowBid μ) := fun x hx => lt_of_lt_of_le ha hx.1
  obtain ⟨KR, hKR⟩ := (((convR μ sel V h hpos hna).locallyLipschitzOn isOpen_Ioi).mono
    hsub).exists_lipschitzOnWith_of_compact isCompact_Icc
  obtain ⟨KG, hKG⟩ := (((convG μ sel V h hpos hna j).locallyLipschitzOn isOpen_Ioi).mono
    hsub).exists_lipschitzOnWith_of_compact isCompact_Icc
  have hpos' : ∀ x ∈ Icc a b, 0 < topCDF μ x := fun x hx => hpos x (hsub hx)
  have hF : LipschitzOnWith KR (topCDF μ) (Icc a b) := by
    have := lip_inv _ _ _ hKR (fun x hx => by
      rw [le_div_iff₀ (hpos' x hx), one_mul]; exact topCDF_le_one μ x)
    refine lip_congr this (fun x _ => ?_)
    simp only [one_div_one_div]
  have hG : LipschitzOnWith KG (compCDF μ j) (Icc a b) := by
    have := lip_inv _ _ _ hKG (fun x hx => by
      rw [le_div_iff₀ (comp_pos_of_top μ x (hpos' x hx) j), one_mul]; exact compCDF_le_one μ j x)
    refine lip_congr this (fun x _ => ?_)
    simp only [one_div_one_div]
  have hGa : 0 < compCDF μ j a := comp_pos_of_top μ a (hpos a ha) j
  obtain ⟨K, hK⟩ := lip_div (Icc a b) (topCDF μ) (compCDF μ j) KR KG (compCDF μ j a) hGa hF hG
    (fun x hx => compCDF_mono μ j hx.1) (fun x _ => compCDF_le_one μ j x)
    (fun x _ => by rw [abs_of_nonneg (topCDF_nonneg μ x)]; exact topCDF_le_one μ x)
  refine ⟨K, lip_congr hK (fun x hx => ?_)⟩
  have hGx : 0 < compCDF μ j x := comp_pos_of_top μ x (hpos' x hx) j
  rw [top_eq μ j x]; field_simp

theorem hold (j : Fin (n + 1)) : ∀ᵐ p ∂(μ j), ∀ t₁ t₂, max p.2 (lowBid μ) ≤ t₁ → t₁ ≤ t₂ →
    (p.1 - t₂) * compCDF μ j t₂ ≤ (p.1 - t₁) * compCDF μ j t₁ := by
  haveI := h.prob
  filter_upwards [h.good j, ae_cdf_pos μ j] with p hgood hcdf
  obtain ⟨hv0, hvV, hbv, hopt⟩ := hgood
  intro t₁ t₂ h1 h12
  set g := lowBid μ with hg
  set v := p.1 with hv
  set b := p.2 with hb
  have hGm := compCDF_mono μ j h12
  have hG1 := compCDF_nonneg μ j t₁
  have hG2 := compCDF_nonneg μ j t₂
  have hbt1 : b ≤ t₁ := (le_max_left _ _).trans h1
  have hgt1 : g ≤ t₁ := (le_max_right _ _).trans h1
  rcases le_or_gt v t₁ with hvt1 | hvt1
  · nlinarith [mul_nonneg (sub_nonneg.mpr h12) hG2, mul_nonneg (sub_nonneg.mpr hvt1) (sub_nonneg.mpr hGm)]
  rcases le_or_gt v t₂ with hvt2 | hvt2
  · nlinarith [mul_nonneg (sub_nonneg.mpr hvt2) hG2, mul_nonneg (sub_nonneg.mpr hvt1.le) hG1]
  have hvg : g < v := lt_of_le_of_lt hgt1 hvt1
  -- the type earns positive utility
  set a₀ := (g + v) / 2 with ha₀
  have ha₀g : g < a₀ := by rw [ha₀]; linarith
  have ha₀v : a₀ < v := by rw [ha₀]; linarith
  have hGa₀ : 0 < compCDF μ j a₀ := comp_pos_of_top μ a₀ (hpos a₀ ha₀g) j
  have hU : 0 < (v - b) * winProb μ sel j b := by
    have := hopt a₀
    rw [win_eq μ sel V h hna j a₀ ha₀g] at this
    have : 0 < (v - a₀) * compCDF μ j a₀ := mul_pos (by linarith) hGa₀
    linarith
  have hb0 : 0 ≤ b := by
    by_contra hb0
    rw [win_neg μ sel j b (not_le.mp hb0), mul_zero] at hU
    exact lt_irrefl _ hU
  have hW : 0 < winProb μ sel j b := by
    rcases (win_nonneg μ sel V h j b).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at hU; exact absurd hU (lt_irrefl _)
  have hbg : g ≤ b := by
    by_contra hlt
    push Not at hlt
    have h0 := top_zero_below μ b hb0 hlt
    rw [top_eq μ j b] at h0
    have hGb : compCDF μ j b = 0 := by
      rcases mul_eq_zero.mp h0 with h' | h'
      · exact absurd h' hcdf.ne'
      · exact h'
    have := win_le μ sel V h j b hb0
    linarith
  have hopt' : ∀ a, g < a → (v - a) * compCDF μ j a ≤ (v - b) * compCDF μ j b := by
    intro a ha
    have h1 := hopt a
    rw [win_eq μ sel V h hna j a ha] at h1
    have h2 := win_le μ sel V h j b hb0
    have h3 : (v - b) * winProb μ sel j b ≤ (v - b) * compCDF μ j b :=
      mul_le_mul_of_nonneg_left h2 (by linarith)
    linarith
  rcases eq_or_lt_of_le h12 with heq | h12'
  · rw [heq]
  rcases eq_or_lt_of_le hbt1 with hb1 | hb1
  · rw [← hb1]; exact hopt' t₂ (by linarith)
  -- main case: b < t₁ < t₂ < v
  have ht1g : g < t₁ := lt_of_le_of_lt hbg hb1
  have hG1p : 0 < compCDF μ j t₁ := comp_pos_of_top μ t₁ (hpos t₁ ht1g) j
  have hG2p : 0 < compCDF μ j t₂ := comp_pos_of_top μ t₂ (hpos t₂ (by linarith)) j
  set φ₂ := (v - t₂) * compCDF μ j t₂ with hφ₂
  have hφ₂p : 0 < φ₂ := mul_pos (by linarith) hG2p
  have hφb := hopt' t₂ (by linarith)
  have hGbp : 0 < compCDF μ j b := by
    rcases (compCDF_nonneg μ j b).lt_or_eq with h' | h'
    · exact h'
    · rw [← h', mul_zero] at hφb; linarith
  -- convexity inequality at the base point b, via a right limit
  have hconv := convG μ sel V h hpos hna j
  have key : (t₂ - b) * (1 / compCDF μ j t₁) ≤
      (t₂ - t₁) * (1 / compCDF μ j b) + (t₁ - b) * (1 / compCDF μ j t₂) := by
    have hcw : ContinuousWithinAt (fun s => 1 / compCDF μ j s) (Ioi b) b :=
      ((continuousWithinAt_const.div (compCDF_rc μ j b) hGbp.ne')).mono Ioi_subset_Ici_self
    have hT : Tendsto (fun s => (t₂ - t₁) * (1 / compCDF μ j s) + (t₁ - s) * (1 / compCDF μ j t₂)
        - (t₂ - s) * (1 / compCDF μ j t₁)) (𝓝[>] b)
        (𝓝 ((t₂ - t₁) * (1 / compCDF μ j b) + (t₁ - b) * (1 / compCDF μ j t₂)
          - (t₂ - b) * (1 / compCDF μ j t₁))) := by
      have hid : Tendsto (fun s : ℝ => s) (𝓝[>] b) (𝓝 b) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      exact ((tendsto_const_nhds.mul hcw.tendsto).add
        ((tendsto_const_nhds.sub hid).mul_const _)).sub ((tendsto_const_nhds.sub hid).mul_const _)
    have hev : ∀ᶠ s in 𝓝[>] b, 0 ≤ (t₂ - t₁) * (1 / compCDF μ j s) +
        (t₁ - s) * (1 / compCDF μ j t₂) - (t₂ - s) * (1 / compCDF μ j t₁) := by
      filter_upwards [Ioo_mem_nhdsGT hb1] with s hs
      have := conv_three hconv (lt_of_le_of_lt hbg hs.1) hs.2 h12'
      linarith
    have := ge_of_tendsto hT hev
    linarith
  have hYb : 1 / compCDF μ j b ≤ (v - b) / φ₂ := by
    rw [div_le_div_iff₀ hGbp hφ₂p]; linarith
  have hY2 : 1 / compCDF μ j t₂ = (v - t₂) / φ₂ := by
    rw [hφ₂]; field_simp
  have k2 : (t₂ - b) * (1 / compCDF μ j t₁) ≤ (t₂ - b) * ((v - t₁) / φ₂) := by
    have := mul_le_mul_of_nonneg_left hYb (show 0 ≤ t₂ - t₁ by linarith)
    rw [hY2] at key
    have e : (t₂ - t₁) * ((v - b) / φ₂) + (t₁ - b) * ((v - t₂) / φ₂) = (t₂ - b) * ((v - t₁) / φ₂) := by
      field_simp; ring
    linarith
  have k3 : 1 / compCDF μ j t₁ ≤ (v - t₁) / φ₂ := le_of_mul_le_mul_left k2 (by linarith)
  rw [div_le_div_iff₀ hG1p hφ₂p] at k3
  linarith

end fin

end RCAux

theorem solution {n : ℕ} (μ : Fin (n + 1) → Measure (ℝ × ℝ))
    (sel : (Fin (n + 1) → ℝ) → Fin (n + 1) → ℝ) (V : ℝ) (h : JLPot.FPEq μ sel V)
    (hpos : ∀ t, JLPot.lowBid μ < t → 0 < JLPot.topCDF μ t)
    (hna : ∀ j t, JLPot.lowBid μ < t → μ j {p : ℝ × ℝ | p.2 = t} = 0) :
    (∀ j a b, JLPot.lowBid μ < a → ∃ K : NNReal, LipschitzOnWith K (JLPot.bidCDF μ j) (Set.Icc a b)) ∧
    (∀ j, ∀ᵐ p ∂(μ j), ∀ t₁ t₂, max p.2 (JLPot.lowBid μ) ≤ t₁ → t₁ ≤ t₂ →
      (p.1 - t₂) * JLPot.compCDF μ j t₂ ≤ (p.1 - t₁) * JLPot.compCDF μ j t₁) :=
  ⟨fun j a b ha => RCAux.lipB μ sel V h hpos hna j a b ha, fun j => RCAux.hold μ sel V h hpos hna j⟩

