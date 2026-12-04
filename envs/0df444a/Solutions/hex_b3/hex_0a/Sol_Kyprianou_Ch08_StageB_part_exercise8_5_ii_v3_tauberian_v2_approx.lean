-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.part_exercise8_5_ii_v3_tauberian_v2_approx
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-12-03T17:00:33.792835+00:00
-- url     : https://prove2.me/submissions/06c038d6-a4ed-457d-bf29-7bb103a8f20c

import Mathlib
set_option autoImplicit false
open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

theorem solution :
    ∀ (a b ε : ℝ), 0 < a → a < b → b < 1 → 0 < ε →
    ∃ q : Polynomial ℝ, q.coeff 0 = 0 ∧
      (∀ u : ℝ, u ∈ Set.Icc (0 : ℝ) 1 → 0 ≤ q.eval u) ∧
      (∀ u : ℝ, u ∈ Set.Icc (0 : ℝ) 1 →
        q.eval u ≤ (Set.Icc a b).indicator 1 u + ε) ∧
      (∫ u in Set.Icc (0 : ℝ) 1,
          |q.eval u - (Set.Icc a b).indicator 1 u| ∂volume < ε) ∧
      (∫ u in Set.Icc (0 : ℝ) 1,
          |q.eval u - (Set.Icc a b).indicator 1 u| * (-Real.log u) ∂volume < ε) := by
  intro a b ε ha hab hb1 hε
  -- `M` bounds `-log` on `[a, 1]`.
  set M : ℝ := -Real.log a + 1 with hMdef
  have hMpos : 0 < M := by
    have h1 : Real.log a < 0 := Real.log_neg ha (by linarith)
    rw [hMdef]; linarith
  -- Choice of the transition half-width `η`.
  obtain ⟨η, hη0, hηM, hηab, hηa, hηε⟩ :
      ∃ η : ℝ, 0 < η ∧ 2 * η * M < ε / 4 ∧ η < (b - a) / 2 ∧ η < a ∧ 2 * η < ε / 4 := by
    set c : ℝ := min (ε / (16 * M)) (min ((b - a) / 4) (min (a / 2) (ε / 16))) with hcdef
    have hcpos : 0 < c := by
      rw [hcdef]
      exact lt_min (by positivity) (lt_min (by linarith) (lt_min (by linarith) (by positivity)))
    refine ⟨c / 2, by linarith, ?_, ?_, ?_, ?_⟩
    · have h1 : c ≤ ε / (16 * M) := by rw [hcdef]; exact min_le_left _ _
      have h2 : ε / (16 * M) * M = ε / 16 := by
        field_simp
      have : 2 * (c / 2) * M = c * M := by ring
      rw [this]
      calc c * M ≤ (ε / (16 * M)) * M := by
            exact mul_le_mul_of_nonneg_right h1 hMpos.le
        _ = ε / 16 := h2
        _ < ε / 4 := by linarith
    · have h1 : c ≤ (b - a) / 4 := by
        rw [hcdef]; exact le_trans (min_le_right _ _) (min_le_left _ _)
      linarith
    · have h1 : c ≤ a / 2 := by
        rw [hcdef]
        exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      linarith
    · have h1 : c ≤ ε / 16 := by
        rw [hcdef]
        exact le_trans (min_le_right _ _)
          (le_trans (min_le_right _ _) (min_le_right _ _))
      linarith
  -- Choice of the uniform-approximation tolerance `δ`.
  obtain ⟨δ, hδ0, hδε⟩ :
      ∃ δ : ℝ, 0 < δ ∧ δ < ε / 4 ∧ δ * (1 + M) < ε / 4 := by
    set c : ℝ := min (ε / 8) (ε / (8 * (1 + M))) with hcdef
    have hM1 : (0:ℝ) < 1 + M := by linarith
    have hcpos : 0 < c := by
      rw [hcdef]; exact lt_min (by positivity) (by positivity)
    refine ⟨c / 2, by linarith, ?_, ?_⟩
    · have h1 : c ≤ ε / 8 := by rw [hcdef]; exact min_le_left _ _
      linarith
    · have h1 : c ≤ ε / (8 * (1 + M)) := by rw [hcdef]; exact min_le_right _ _
      have h2 : (ε / (8 * (1 + M))) * (1 + M) = ε / 8 := by field_simp
      calc (c / 2) * (1 + M) ≤ (ε / (8 * (1 + M))) * (1 + M) := by
            exact mul_le_mul_of_nonneg_right (by linarith [h1]) hM1.le
        _ = ε / 8 := h2
        _ < ε / 4 := by linarith
  -- The continuous minorant `φr` of the step function.
  set φr : ℝ → ℝ := fun u => min 1 (max 0 (min ((u - a) / η) ((b - u) / η))) with hφrdef
  have hφcont : Continuous φr := by
    have h1 : Continuous fun u : ℝ => (u - a) / η :=
      (continuous_id.sub continuous_const).div_const η
    have h2 : Continuous fun u : ℝ => (b - u) / η :=
      (continuous_const.sub continuous_id).div_const η
    exact continuous_const.min (continuous_const.max (h1.min h2))
  have hφ01 : ∀ u : ℝ, 0 ≤ φr u ∧ φr u ≤ 1 := by
    intro u
    exact ⟨le_min (by norm_num) (le_max_left 0 _), min_le_left 1 _⟩
  have hφ1 : ∀ u : ℝ, u ∈ Set.Icc (a + η) (b - η) → φr u = 1 := by
    intro u hu
    have ht1 : 1 ≤ (u - a) / η := by
      rw [le_div_iff₀ hη0]; linarith [hu.1]
    have ht2 : 1 ≤ (b - u) / η := by
      rw [le_div_iff₀ hη0]; linarith [hu.2]
    have hm : (1:ℝ) ≤ min ((u - a) / η) ((b - u) / η) := le_min ht1 ht2
    show min 1 (max 0 (min ((u - a) / η) ((b - u) / η))) = 1
    rw [max_eq_right (by linarith : (0:ℝ) ≤ min ((u - a) / η) ((b - u) / η)),
      min_eq_left hm]
  have hφ0 : ∀ u : ℝ, u ∉ Set.Icc a b → φr u = 0 := by
    intro u hu
    by_cases h1 : u < a
    · have ht1 : (u - a) / η < 0 := div_neg_of_neg_of_pos (by linarith) hη0
      have hm : min ((u - a) / η) ((b - u) / η) ≤ 0 :=
        le_trans (min_le_left _ _) ht1.le
      show min 1 (max 0 (min ((u - a) / η) ((b - u) / η))) = 0
      rw [max_eq_left hm, min_eq_right (by norm_num : (0:ℝ) ≤ 1)]
    · have h2 : b < u := by
        by_contra hc
        exact hu (Set.mem_Icc.2 ⟨le_of_not_gt h1, le_of_not_gt hc⟩)
      have ht2 : (b - u) / η < 0 := div_neg_of_neg_of_pos (by linarith) hη0
      have hm : min ((u - a) / η) ((b - u) / η) ≤ 0 :=
        le_trans (min_le_right _ _) ht2.le
      show min 1 (max 0 (min ((u - a) / η) ((b - u) / η))) = 0
      rw [max_eq_left hm, min_eq_right (by norm_num : (0:ℝ) ≤ 1)]
  -- The transition set.
  set T : Set ℝ := Set.Icc a (a + η) ∪ Set.Icc (b - η) b with hTdef
  have hTmeas : MeasurableSet T := measurableSet_Icc.union measurableSet_Icc
  have hTsub : T ⊆ Set.Icc a b := by
    intro u hu
    rcases hu with h | h
    · exact ⟨h.1, by linarith [h.2, hηab, hη0]⟩
    · exact ⟨by linarith [h.1, hηab, hη0], h.2⟩
  have hTnn : ∀ a : ℝ, (0:ℝ) ≤ T.indicator 1 a :=
    Set.indicator_nonneg (fun x _ => zero_le_one)
  have hφdiff : ∀ u : ℝ,
      |φr u - (Set.Icc a b).indicator 1 u| ≤ T.indicator 1 u := by
    intro u
    by_cases hu1 : u ∈ Set.Icc (a + η) (b - η)
    · have h1 : φr u = 1 := hφ1 u hu1
      have hmem : u ∈ Set.Icc a b :=
        ⟨by linarith [hu1.1, hη0.le], by linarith [hu1.2, hη0.le]⟩
      rw [h1, Set.indicator_of_mem hmem, Pi.one_apply]
      simp only [sub_self, abs_zero]
      exact hTnn u
    by_cases hu2 : u ∈ Set.Icc a b
    · have hTmem : u ∈ T := by
        by_cases hcase : u ≤ a + η
        · exact Or.inl ⟨hu2.1, hcase⟩
        · have hau : a + η ≤ u := le_of_lt (lt_of_not_ge hcase)
          have hub : b - η ≤ u :=
            le_of_lt (lt_of_not_ge (fun hle => hu1 ⟨hau, hle⟩))
          exact Or.inr ⟨hub, hu2.2⟩
      rw [Set.indicator_of_mem hu2, Pi.one_apply, Set.indicator_of_mem hTmem, Pi.one_apply]
      have h01 := hφ01 u
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · have h1 : φr u = 0 := hφ0 u hu2
      rw [h1, Set.indicator_of_notMem hu2]
      simp only [sub_self, abs_zero]
      exact hTnn u
  -- `φ` as a continuous map on the unit interval.
  set φ : C(unitInterval, ℝ) := ⟨fun x => φr (x : ℝ), hφcont.comp continuous_subtype_val⟩ with hφdef
  have hφapply : ∀ x : unitInterval, φ x = φr (x : ℝ) := fun x => rfl
  -- Uniform approximation: choose `N`.
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1),
      |bernsteinApproximation N φ ⟨u, hu⟩ - φr u| < δ := by
    have hU := bernsteinApproximation_uniform φ
    have hball : ∀ᶠ n in atTop, bernsteinApproximation n φ ∈ Metric.ball φ δ :=
      hU.eventually (Metric.ball_mem_nhds φ hδ0)
    obtain ⟨N, hN⟩ := hball.exists
    refine ⟨N, fun u hu => ?_⟩
    have hd : dist (bernsteinApproximation N φ ⟨u, hu⟩) (φ ⟨u, hu⟩)
        ≤ dist (bernsteinApproximation N φ) φ :=
      ContinuousMap.dist_apply_le_dist _
    have hlt : dist (bernsteinApproximation N φ) φ < δ := by
      have h := hN; rwa [Metric.mem_ball] at h
    rw [Real.dist_eq, hφapply] at hd
    exact lt_of_le_of_lt hd hlt
  -- The Bernstein polynomial.
  set q : Polynomial ℝ :=
    ∑ k : Fin (N + 1), Polynomial.C (φ (bernstein.z k)) * bernsteinPolynomial ℝ N k with hqdef
  have hbridge : ∀ (u : ℝ) (hu : u ∈ Set.Icc (0:ℝ) 1),
      q.eval u = bernsteinApproximation N φ ⟨u, hu⟩ := by
    intro u hu
    have e1 : q.eval u = ∑ k : Fin (N + 1), φ (bernstein.z k) *
        ((N.choose k : ℝ) * u ^ (k : ℕ) * (1 - u) ^ (N - k)) := by
      simp only [hqdef, Polynomial.eval_finset_sum, Polynomial.eval_mul, Polynomial.eval_C,
        bernsteinPolynomial, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one,
        Polynomial.eval_sub, Polynomial.eval_natCast, Polynomial.eval_ofNat]
    have e2 : bernsteinApproximation N φ ⟨u, hu⟩ = ∑ k : Fin (N + 1),
        ((N.choose k : ℝ) * u ^ (k : ℕ) * (1 - u) ^ (N - k)) * φ (bernstein.z k) := by
      rw [bernsteinApproximation.apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [bernstein_apply, smul_eq_mul]
    rw [e1, e2]
    exact Finset.sum_congr rfl (fun k _ => by ring)
  have hq0 : q.coeff 0 = 0 := by
    rw [Polynomial.coeff_zero_eq_eval_zero, hbridge 0 (by simp)]
    show (bernsteinApproximation N φ) (0 : unitInterval) = 0
    rw [bernsteinApproximation.apply_zero, hφapply]
    show φr (0:ℝ) = 0
    exact hφ0 0 (by
      rw [Set.mem_Icc]; push_neg; intro h; linarith)
  have hqpos : ∀ u : ℝ, u ∈ Set.Icc (0:ℝ) 1 → 0 ≤ q.eval u := by
    intro u hu
    rw [hbridge u hu, bernsteinApproximation.apply]
    apply Finset.sum_nonneg
    intro k _
    rw [smul_eq_mul, hφapply]
    exact mul_nonneg bernstein_nonneg (hφ01 _).1
  have hqle : ∀ u : ℝ, u ∈ Set.Icc (0:ℝ) 1 →
      q.eval u ≤ (Set.Icc a b).indicator 1 u + ε := by
    intro u hu
    have h1 : q.eval u ≤ φr u + δ := by
      rw [hbridge u hu]
      have h2 := hN u hu
      have h3 : bernsteinApproximation N φ ⟨u, hu⟩ - φr u ≤ δ :=
        le_trans (le_abs_self _) h2.le
      linarith
    have h2 : φr u ≤ (Set.Icc a b).indicator 1 u := by
      by_cases hu2 : u ∈ Set.Icc a b
      · rw [Set.indicator_of_mem hu2, Pi.one_apply]; exact (hφ01 u).2
      · rw [Set.indicator_of_notMem hu2]; exact le_of_eq (hφ0 u hu2)
    linarith [hδε.1]
  -- Integrability facts
  have hw : ∀ u ∈ Set.Icc (0:ℝ) 1, 0 ≤ -Real.log u := by
    intro u hu
    have h1 : Real.log u ≤ 0 := Real.log_nonpos hu.1 (le_trans hu.2 (by norm_num))
    linarith
  have aesm_of_int : ∀ {g : ℝ → ℝ}, IntegrableOn g (Set.Icc 0 1) volume →
      AEStronglyMeasurable g (volume.restrict (Set.Icc 0 1)) :=
    fun h => h.aestronglyMeasurable
  have hIntq : IntegrableOn (fun u => q.eval u) (Set.Icc 0 1) volume :=
    q.continuous.integrableOn_Icc
  have hIntφ : IntegrableOn φr (Set.Icc 0 1) volume :=
    hφcont.integrableOn_Icc
  have hIntind : IntegrableOn ((Set.Icc a b).indicator 1) (Set.Icc 0 1) volume :=
    (integrableOn_const (C := (1:ℝ)) (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).indicator measurableSet_Icc
  have hIntT : IntegrableOn (T.indicator 1) (Set.Icc 0 1) volume :=
    (integrableOn_const (C := (1:ℝ)) (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).indicator hTmeas
  have hIntlog : IntegrableOn (fun u => -Real.log u) (Set.Icc 0 1) volume := by
    have h := intervalIntegral.intervalIntegrable_log' (a := (0:ℝ)) (b := 1)
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)] at h
    exact h.neg
  have hlogint : ∫ u in Set.Icc (0:ℝ) 1, -Real.log u = 1 := by
    have h1 : ∫ u in Set.Icc (0:ℝ) 1, Real.log u = ∫ u in (0:ℝ)..1, Real.log u := by
      rw [integral_Icc_eq_integral_Ioc,
        ← intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1)]
    have h2 : ∫ u in (0:ℝ)..1, Real.log u = -1 := by
      rw [integral_log]
      simp
    rw [integral_neg, h1, h2]; norm_num
  have hInt1 : IntegrableOn (fun u => |q.eval u - φr u|) (Set.Icc 0 1) volume := by
    apply Integrable.mono' (integrableOn_const (C := δ) (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top))
      (AEStronglyMeasurable.norm (aesm_of_int (hIntq.sub hIntφ)))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    simp only [Pi.sub_apply, Real.norm_eq_abs, abs_abs, abs_of_nonneg hδ0.le]
    rw [hbridge u hu]
    exact (hN u hu).le
  have hInt2 : IntegrableOn (fun u => |φr u - (Set.Icc a b).indicator 1 u|)
      (Set.Icc 0 1) volume := by
    apply Integrable.mono' hIntT
      (AEStronglyMeasurable.norm (show AEStronglyMeasurable (φr - (Set.Icc a b).indicator 1)
        (volume.restrict (Set.Icc 0 1)) from
        hφcont.aestronglyMeasurable.sub
          (measurable_one.indicator measurableSet_Icc).aestronglyMeasurable))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    simp only [Real.norm_eq_abs, abs_abs, abs_of_nonneg (hTnn u)]
    exact hφdiff u
  have hIntstep : IntegrableOn (fun u => |q.eval u - (Set.Icc a b).indicator 1 u|)
      (Set.Icc 0 1) volume := by
    apply Integrable.mono' (hInt1.add hInt2)
      (AEStronglyMeasurable.norm (aesm_of_int (hIntq.sub hIntind)))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    have hsum : (0:ℝ) ≤ |q.eval u - φr u| + |φr u - (Set.Icc a b).indicator 1 u| :=
      add_nonneg (abs_nonneg _) (abs_nonneg _)
    simp only [Real.norm_eq_abs, abs_abs, abs_of_nonneg hsum]
    exact abs_sub_le _ _ _
  have hI1 : ∫ u in Set.Icc a (a + η), (1:ℝ) = η := by
    rw [setIntegral_const]
    simp [measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (show (0:ℝ) ≤ η from hη0.le)]
  have hI2 : ∫ u in Set.Icc (b - η) b, (1:ℝ) = η := by
    rw [setIntegral_const]
    have hbb : b - (b - η) = η := by ring
    simp [measureReal_def, Real.volume_Icc,
      ENNReal.toReal_ofReal (show (0:ℝ) ≤ η from hη0.le), hbb]
  have hvolT : ∫ u in Set.Icc (0:ℝ) 1, T.indicator 1 u ≤ 2 * η := by
    have hsub1 : Set.Icc a (a + η) ⊆ Set.Icc (0:ℝ) 1 :=
      fun x hx => ⟨le_trans ha.le hx.1, le_trans hx.2 (by linarith [hηab, hab])⟩
    have hsub2 : Set.Icc (b - η) b ⊆ Set.Icc (0:ℝ) 1 :=
      fun x hx => ⟨by linarith [hx.1, hηab, hab, ha], le_trans hx.2 hb1.le⟩
    have hT1nn : ∀ x : ℝ, (0:ℝ) ≤ (Set.Icc a (a + η)).indicator 1 x :=
      Set.indicator_nonneg (fun x _ => zero_le_one)
    have hT2nn : ∀ x : ℝ, (0:ℝ) ≤ (Set.Icc (b - η) b).indicator 1 x :=
      Set.indicator_nonneg (fun x _ => zero_le_one)
    have hIntT1 : IntegrableOn ((Set.Icc a (a + η)).indicator 1) (Set.Icc 0 1) volume :=
      (integrableOn_const (C := (1:ℝ)) (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).indicator measurableSet_Icc
    have hIntT2 : IntegrableOn ((Set.Icc (b - η) b).indicator 1) (Set.Icc 0 1) volume :=
      (integrableOn_const (C := (1:ℝ)) (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)).indicator measurableSet_Icc
    have hpt : ∀ u : ℝ, T.indicator (1 : ℝ → ℝ) u
        ≤ (Set.Icc a (a + η)).indicator (1 : ℝ → ℝ) u
          + (Set.Icc (b - η) b).indicator (1 : ℝ → ℝ) u := by
      intro u
      by_cases hu : u ∈ T
      · rcases hu with h | h
        · have h1 : (1 : ℝ → ℝ) u = 1 := Pi.one_apply u
          rw [Set.indicator_of_mem (s := T) (a := u) (Or.inl h : u ∈ T), Set.indicator_of_mem h, h1]
          have := hT2nn u
          linarith
        · have h1 : (1 : ℝ → ℝ) u = 1 := Pi.one_apply u
          rw [Set.indicator_of_mem (s := T) (a := u) (Or.inr h : u ∈ T), Set.indicator_of_mem h, h1]
          have := hT1nn u
          linarith
      · rw [Set.indicator_of_notMem hu]
        exact add_nonneg (hT1nn u) (hT2nn u)
    have e1 : ∫ u in Set.Icc (0:ℝ) 1, (Set.Icc a (a + η)).indicator 1 u = η := by
      calc ∫ u in Set.Icc (0:ℝ) 1, (Set.Icc a (a + η)).indicator 1 u
          = ∫ u, (Set.Icc (0:ℝ) 1).indicator ((Set.Icc a (a + η)).indicator 1) u :=
            (integral_indicator measurableSet_Icc).symm
        _ = ∫ u, ((Set.Icc (0:ℝ) 1) ∩ Set.Icc a (a + η)).indicator 1 u := by
            congr 1
            funext u
            rw [Set.indicator_indicator]
        _ = ∫ u in Set.Icc a (a + η), (1 : ℝ → ℝ) u := by
            rw [Set.inter_eq_right.2 hsub1]
            exact integral_indicator measurableSet_Icc
        _ = η := hI1
    have e2 : ∫ u in Set.Icc (0:ℝ) 1, (Set.Icc (b - η) b).indicator 1 u = η := by
      calc ∫ u in Set.Icc (0:ℝ) 1, (Set.Icc (b - η) b).indicator 1 u
          = ∫ u, (Set.Icc (0:ℝ) 1).indicator ((Set.Icc (b - η) b).indicator 1) u :=
            (integral_indicator measurableSet_Icc).symm
        _ = ∫ u, ((Set.Icc (0:ℝ) 1) ∩ Set.Icc (b - η) b).indicator 1 u := by
            congr 1
            funext u
            rw [Set.indicator_indicator]
        _ = ∫ u in Set.Icc (b - η) b, (1 : ℝ → ℝ) u := by
            rw [Set.inter_eq_right.2 hsub2]
            exact integral_indicator measurableSet_Icc
        _ = η := hI2
    calc ∫ u in Set.Icc (0:ℝ) 1, T.indicator 1 u
        ≤ ∫ u in Set.Icc (0:ℝ) 1, ((Set.Icc a (a + η)).indicator 1 u
            + (Set.Icc (b - η) b).indicator 1 u) :=
          setIntegral_mono_on hIntT (hIntT1.add hIntT2) measurableSet_Icc (fun u _ => hpt u)
      _ = (∫ u in Set.Icc (0:ℝ) 1, (Set.Icc a (a + η)).indicator 1 u)
            + ∫ u in Set.Icc (0:ℝ) 1, (Set.Icc (b - η) b).indicator 1 u :=
          integral_add hIntT1 hIntT2
      _ = η + η := by rw [e1, e2]
      _ = 2 * η := by ring
  have hL1 : ∫ u in Set.Icc (0:ℝ) 1, |q.eval u - (Set.Icc a b).indicator 1 u| < ε := by
    have step1 : ∫ u in Set.Icc (0:ℝ) 1, |q.eval u - (Set.Icc a b).indicator 1 u|
        ≤ (∫ u in Set.Icc (0:ℝ) 1, |q.eval u - φr u|)
          + ∫ u in Set.Icc (0:ℝ) 1, |φr u - (Set.Icc a b).indicator 1 u| := by
      calc ∫ u in Set.Icc (0:ℝ) 1, |q.eval u - (Set.Icc a b).indicator 1 u|
          ≤ ∫ u in Set.Icc (0:ℝ) 1, (|q.eval u - φr u|
              + |φr u - (Set.Icc a b).indicator 1 u|) :=
            integral_mono hIntstep (hInt1.add hInt2) (fun u => abs_sub_le _ _ _)
        _ = _ := integral_add hInt1 hInt2
    have b1 : ∫ u in Set.Icc (0:ℝ) 1, |q.eval u - φr u| ≤ δ := by
      have hδint : ∫ u in Set.Icc (0:ℝ) 1, δ = δ := by
        rw [setIntegral_const]
        simp [measureReal_def, Real.volume_Icc]
      rw [← hδint]
      apply setIntegral_mono_on hInt1 (integrableOn_const (C := δ) (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)) measurableSet_Icc
      intro u hu
      rw [hbridge u hu]
      exact (hN u hu).le
    have b2 : ∫ u in Set.Icc (0:ℝ) 1, |φr u - (Set.Icc a b).indicator 1 u| ≤ 2 * η := by
      calc ∫ u in Set.Icc (0:ℝ) 1, |φr u - (Set.Icc a b).indicator 1 u|
          ≤ ∫ u in Set.Icc (0:ℝ) 1, T.indicator 1 u :=
            setIntegral_mono_on hInt2 hIntT measurableSet_Icc (fun u _ => hφdiff u)
        _ ≤ 2 * η := hvolT
    linarith [step1, b1, b2, hδε.1, hηε, hε]
  have key : ∀ u ∈ Set.Icc (0:ℝ) 1, |q.eval u - (Set.Icc a b).indicator 1 u|
      * (-Real.log u) ≤ δ * (-Real.log u) + M * T.indicator 1 u := by
    intro u hu
    have hw0 := hw u hu
    have htri : |q.eval u - (Set.Icc a b).indicator 1 u|
        ≤ |q.eval u - φr u| + |φr u - (Set.Icc a b).indicator 1 u| := abs_sub_le _ _ _
    have hqφ : |q.eval u - φr u| ≤ δ := by
      rw [hbridge u hu]
      exact (hN u hu).le
    have g2 : |φr u - (Set.Icc a b).indicator 1 u| * (-Real.log u)
        ≤ M * T.indicator 1 u := by
      by_cases huT : u ∈ T
      · have hwM : -Real.log u ≤ M := by
          have h1 : Real.log a ≤ Real.log u := Real.log_le_log ha (hTsub huT).1
          rw [hMdef]; linarith
        have habs : |φr u - (Set.Icc a b).indicator 1 u| ≤ 1 := by
          have h01 := hφ01 u
          by_cases hu2 : u ∈ Set.Icc a b
          · rw [Set.indicator_of_mem hu2, Pi.one_apply]
            exact abs_le.2 ⟨by linarith, by linarith⟩
          · rw [Set.indicator_of_notMem hu2]
            simp [hφ0 u hu2, h01]
        calc |φr u - (Set.Icc a b).indicator 1 u| * (-Real.log u)
            ≤ 1 * M := mul_le_mul habs hwM hw0 zero_le_one
          _ = M * 1 := by ring
          _ = M * T.indicator 1 u := by
              rw [Set.indicator_of_mem huT, Pi.one_apply]
      · have h1 : |φr u - (Set.Icc a b).indicator 1 u| = 0 := by
          have hh := hφdiff u
          rw [Set.indicator_of_notMem huT] at hh
          exact abs_eq_zero.1 (le_antisymm (by simpa using hh) (abs_nonneg _))
        rw [h1, zero_mul]
        exact mul_nonneg hMpos.le (hTnn u)
    calc |q.eval u - (Set.Icc a b).indicator 1 u| * (-Real.log u)
        ≤ (|q.eval u - φr u| + |φr u - (Set.Icc a b).indicator 1 u|) * (-Real.log u) :=
          mul_le_mul_of_nonneg_right htri hw0
      _ = |q.eval u - φr u| * (-Real.log u)
            + |φr u - (Set.Icc a b).indicator 1 u| * (-Real.log u) := add_mul _ _ _
      _ ≤ δ * (-Real.log u) + M * T.indicator 1 u :=
          add_le_add (mul_le_mul_of_nonneg_right hqφ hw0) g2
  have hIntw : IntegrableOn (fun u => |q.eval u - (Set.Icc a b).indicator 1 u|
      * (-Real.log u)) (Set.Icc 0 1) volume := by
    apply Integrable.mono' ((hIntlog.const_mul δ).add (hIntT.const_mul M))
      ((AEStronglyMeasurable.norm (aesm_of_int (hIntq.sub hIntind))).mul
        (Real.measurable_log.neg.aestronglyMeasurable))
    filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    simp only [Pi.mul_apply, Pi.sub_apply, Pi.neg_apply, Pi.add_apply, Real.norm_eq_abs, abs_abs,
      abs_of_nonneg (mul_nonneg (abs_nonneg _) (hw u hu)),
      abs_of_nonneg (add_nonneg (mul_nonneg hδ0.le (hw u hu))
        (mul_nonneg hMpos.le (hTnn u)))]
    exact key u hu
  have hL2 : ∫ u in Set.Icc (0:ℝ) 1, |q.eval u - (Set.Icc a b).indicator 1 u|
      * (-Real.log u) < ε := by
    have step : ∫ u in Set.Icc (0:ℝ) 1, |q.eval u - (Set.Icc a b).indicator 1 u|
          * (-Real.log u)
        ≤ (∫ u in Set.Icc (0:ℝ) 1, δ * (-Real.log u))
          + ∫ u in Set.Icc (0:ℝ) 1, M * T.indicator 1 u := by
      calc ∫ u in Set.Icc (0:ℝ) 1, |q.eval u - (Set.Icc a b).indicator 1 u|
              * (-Real.log u)
          ≤ ∫ u in Set.Icc (0:ℝ) 1, (δ * (-Real.log u) + M * T.indicator 1 u) := by
            apply integral_mono_ae hIntw ((hIntlog.const_mul δ).add (hIntT.const_mul M))
            filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
            rw [Pi.add_apply]
            exact key u hu
        _ = _ := integral_add (hIntlog.const_mul δ) (hIntT.const_mul M)
    have p1 : ∫ u in Set.Icc (0:ℝ) 1, δ * (-Real.log u) = δ := by
      rw [integral_const_mul, hlogint, mul_one]
    have p2 : ∫ u in Set.Icc (0:ℝ) 1, M * T.indicator 1 u ≤ M * (2 * η) := by
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left hvolT hMpos.le
    have h2ηM : M * (2 * η) = 2 * η * M := by ring
    linarith [step, p1, p2, h2ηM, hδε.1, hηM, hε]
  exact ⟨q, hq0, hqpos, hqle, hL1, hL2⟩
