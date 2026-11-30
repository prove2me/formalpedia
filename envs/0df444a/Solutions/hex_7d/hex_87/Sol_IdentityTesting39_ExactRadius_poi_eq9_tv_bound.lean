-- Prove2me | solution 1 for IdentityTesting39.ExactRadius.poi_eq9_tv_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T16:39:35.905393+00:00
-- url     : https://prove2.me/submissions/4acff684-5349-4b8d-bfdb-6c4551eec4bb

import Definitions.hex_49.hex_d0.Def_IdentityTesting39_ExactRadius_PoissonExperiments

open MeasureTheory ProbabilityTheory
open scoped BigOperators ENNReal

namespace IdentityTesting39.ExactRadius



/-- Poisson probability as a real function of the (real) rate. -/
noncomputable def poiP (m : ℕ) (x : ℝ) : ℝ := Real.exp (-x) * x ^ m / (m.factorial : ℝ)

lemma poiP_nonneg (m : ℕ) {x : ℝ} (hx : 0 ≤ x) : 0 ≤ poiP m x := by
  unfold poiP; positivity

lemma poiP_pos (m : ℕ) {x : ℝ} (hx : 0 < x) : 0 < poiP m x := by
  unfold poiP; positivity

lemma continuous_poiP (m : ℕ) : Continuous (poiP m) := by
  unfold poiP; fun_prop

lemma poisson_singleton_eq (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    poissonMeasure (Real.toNNReal x) {m} = ENNReal.ofReal (poiP m x) := by
  rw [poissonMeasure_singleton, Real.coe_toNNReal _ hx]; rfl

lemma mixture_singleton (n : ℝ) (hn : 0 ≤ n) (μ : Measure ℝ) (hμ : ∀ᵐ u ∂μ, 0 ≤ u) (m : ℕ) :
    scalarPoissonMixture n μ {m} = ∫⁻ u, ENNReal.ofReal (poiP m (n*u)) ∂μ := by
  unfold scalarPoissonMixture
  rw [Measure.sum_smul_dirac_singleton]
  apply lintegral_congr_ae
  filter_upwards [hμ] with u hu
  exact poisson_singleton_eq m (mul_nonneg hn hu)

lemma poiP_series (a b c : ℝ) (hc : 0 < c) :
    HasSum (fun m => poiP m a * poiP m b / poiP m c) (Real.exp (-a-b+c+a*b/c)) := by
  have h := (NormedSpace.expSeries_div_hasSum_exp (a*b/c)).mul_left (Real.exp (-a) * Real.exp (-b) / Real.exp (-c))
  rw [← Real.exp_eq_exp_ℝ] at h
  have hf : (fun m => poiP m a * poiP m b / poiP m c) = fun i =>
      Real.exp (-a) * Real.exp (-b) / Real.exp (-c) * ((a * b / c) ^ i / (i.factorial : ℝ)) := by
    funext m
    unfold poiP
    have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
    have h2 : c ^ m ≠ 0 := by positivity
    have h3 : Real.exp (-c) ≠ 0 := by positivity
    rw [div_pow, mul_pow]; field_simp
  have hv : Real.exp (-a-b+c+a*b/c) =
      Real.exp (-a) * Real.exp (-b) / Real.exp (-c) * Real.exp (a * b / c) := by
    rw [show -a-b+c+a*b/c = (-a) + (-b) - (-c) + a*b/c by ring, Real.exp_add, Real.exp_sub, Real.exp_add]
  rw [hf, hv]; exact h

lemma exp_le_quad (y : ℝ) : Real.exp y ≤ 1 + y + y^2 * Real.exp |y| := by
  by_cases hy : |y| ≤ 1
  · have h := Real.norm_exp_sub_one_sub_id_le (x := y) (by simpa using hy)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sq_abs] at h
    have h1 : 1 ≤ Real.exp |y| := Real.one_le_exp (abs_nonneg y)
    have := (abs_le.mp h).2
    nlinarith [sq_nonneg y]
  · push Not at hy
    have h1 : 1 ≤ Real.exp |y| := Real.one_le_exp (abs_nonneg y)
    have hy2 : |y| ≤ y^2 := by
      rw [← sq_abs]; nlinarith
    rcases le_or_gt 0 y with h0 | h0
    · rw [abs_of_nonneg h0] at hy hy2 h1 ⊢
      have : 1 ≤ y^2 := by nlinarith
      nlinarith [Real.exp_pos y]
    · rw [abs_of_neg h0] at hy hy2
      have : Real.exp y ≤ 1 := Real.exp_le_one_iff.mpr h0.le
      nlinarith

lemma integrable_id_of_sq (μ : Measure ℝ) [IsProbabilityMeasure μ]
    (h : Integrable (fun u : ℝ => u^2) μ) : Integrable (fun u : ℝ => u) μ := by
  refine Integrable.mono' (h.add (integrable_const 1)) measurable_id.aestronglyMeasurable ?_
  filter_upwards with u
  simp only [Pi.add_apply, Real.norm_eq_abs]
  nlinarith [abs_nonneg u, sq_abs u, sq_nonneg (|u| - 1)]

theorem poi_p10 (c : ℝ) (hc : 0 < c) : ∃ C : ℝ, 0 < C ∧
      ∀ (μ : Measure ℝ) (n R : ℝ), NonnegativeSecondMomentLaw μ →
        0 < n → 0 < scalarMean μ → 0 ≤ R →
        (∀ᵐ u ∂μ, |u-scalarMean μ| ≤ R) → n*R^2/scalarMean μ ≤ c →
        1 + chiSquare (scalarPoissonMixture n μ)
          (poissonMeasure (Real.toNNReal (n*scalarMean μ))) =
            ∫⁻ u, ∫⁻ u', ENNReal.ofReal (Real.exp
              (n*(u-scalarMean μ)*(u'-scalarMean μ)/scalarMean μ)) ∂μ ∂μ ∧
        chiSquare (scalarPoissonMixture n μ)
          (poissonMeasure (Real.toNNReal (n*scalarMean μ))) ≤
            ENNReal.ofReal (C*n^2*(scalarVariance μ)^2/(scalarMean μ)^2) := by
  refine ⟨Real.exp c, Real.exp_pos c, ?_⟩
  intro μ n R hμ hn hr hR hbd hc'
  obtain ⟨hprob, hnn, hsq⟩ := hμ
  set r := scalarMean μ with hrdef
  set v := scalarVariance μ with hvdef
  set t := n / r with htdef
  have ht : 0 < t := div_pos hn hr
  have htR : t * R^2 ≤ c := by rw [htdef]; rw [div_mul_eq_mul_div]; exact hc'
  have hid : Integrable (fun u : ℝ => u) μ := integrable_id_of_sq μ hsq
  have hX : Integrable (fun u : ℝ => u - r) μ := hid.sub (integrable_const r)
  have hX2 : Integrable (fun u : ℝ => (u - r)^2) μ := by
    refine Integrable.mono' ((hsq.const_mul 2).add (integrable_const (2*r^2)))
      (by fun_prop) ?_
    filter_upwards with u
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg (u-r))]
    nlinarith [sq_nonneg (u + r)]
  have hEX : ∫ u, (u - r) ∂μ = 0 := by
    rw [integral_sub hid (integrable_const r), integral_const]; simp [hrdef, scalarMean]
  have hEX2 : ∫ u, (u - r)^2 ∂μ = v := rfl
  -- the chi-square sum as a double integral
  have hQ : ∀ m : ℕ, poissonMeasure (Real.toNNReal (n*r)) {m} = ENNReal.ofReal (poiP m (n*r)) :=
    fun m => poisson_singleton_eq m (by positivity)
  have hP : ∀ m : ℕ, scalarPoissonMixture n μ {m} = ∫⁻ u, ENNReal.ofReal (poiP m (n*u)) ∂μ :=
    mixture_singleton n hn.le μ hnn
  have hmeas : ∀ m : ℕ, Measurable (fun u : ℝ => ENNReal.ofReal (poiP m (n*u))) := fun m =>
    ENNReal.measurable_ofReal.comp ((continuous_poiP m).comp (continuous_const.mul continuous_id)).measurable
  have hident : onePlusChiSquare (scalarPoissonMixture n μ) (poissonMeasure (Real.toNNReal (n*r))) =
      ∫⁻ u, ∫⁻ u', ENNReal.ofReal (Real.exp (n*(u-r)*(u'-r)/r)) ∂μ ∂μ := by
    unfold onePlusChiSquare
    have step1 : ∀ m : ℕ, (scalarPoissonMixture n μ {m})^2 / poissonMeasure (Real.toNNReal (n*r)) {m}
        = ∫⁻ u, ∫⁻ u', ENNReal.ofReal (poiP m (n*u)) * ENNReal.ofReal (poiP m (n*u')) /
            ENNReal.ofReal (poiP m (n*r)) ∂μ ∂μ := by
      intro m
      rw [hP, hQ, sq, div_eq_mul_inv]
      set Q := (ENNReal.ofReal (poiP m (n*r)))⁻¹
      set I := ∫⁻ u, ENNReal.ofReal (poiP m (n*u)) ∂μ
      have e1 : ∀ u : ℝ, ∫⁻ u', ENNReal.ofReal (poiP m (n*u)) * ENNReal.ofReal (poiP m (n*u')) /
            ENNReal.ofReal (poiP m (n*r)) ∂μ = ENNReal.ofReal (poiP m (n*u)) * (I * Q) := by
        intro u
        have : ∀ u' : ℝ, ENNReal.ofReal (poiP m (n*u)) * ENNReal.ofReal (poiP m (n*u')) /
            ENNReal.ofReal (poiP m (n*r)) = (ENNReal.ofReal (poiP m (n*u)) * Q) *
              ENNReal.ofReal (poiP m (n*u')) := by
          intro u'; rw [div_eq_mul_inv]; ring
        simp_rw [this]
        rw [lintegral_const_mul _ (hmeas m)]; ring
      simp_rw [e1]
      rw [lintegral_mul_const _ (hmeas m)]; ring
    simp_rw [step1]
    have hm2 : ∀ m : ℕ, Measurable (fun p : ℝ × ℝ => ENNReal.ofReal (poiP m (n*p.1)) *
        ENNReal.ofReal (poiP m (n*p.2)) / ENNReal.ofReal (poiP m (n*r))) := by
      intro m
      exact (((hmeas m).comp measurable_fst).mul ((hmeas m).comp measurable_snd)).div_const _
    rw [← lintegral_tsum (fun m => ((hm2 m).lintegral_prod_right').aemeasurable)]
    apply lintegral_congr_ae
    filter_upwards [hnn] with u hu
    have hm3 : ∀ m : ℕ, Measurable (fun y : ℝ => ENNReal.ofReal (poiP m (n*u)) *
        ENNReal.ofReal (poiP m (n*y)) / ENNReal.ofReal (poiP m (n*r))) :=
      fun m => (measurable_const.mul (hmeas m)).div_const _
    rw [← lintegral_tsum (fun m => (hm3 m).aemeasurable)]
    apply lintegral_congr_ae
    filter_upwards [hnn] with u' hu'
    have hpos : 0 < n*r := mul_pos hn hr
    have hs := poiP_series (n*u) (n*u') (n*r) hpos
    have hterm : ∀ m : ℕ, ENNReal.ofReal (poiP m (n*u)) * ENNReal.ofReal (poiP m (n*u')) /
        ENNReal.ofReal (poiP m (n*r)) = ENNReal.ofReal (poiP m (n*u) * poiP m (n*u') / poiP m (n*r)) := by
      intro m
      rw [ENNReal.ofReal_div_of_pos (poiP_pos m hpos), ENNReal.ofReal_mul (poiP_nonneg m (by positivity))]
    simp_rw [hterm]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by
      have := poiP_nonneg m (mul_nonneg hn.le hu); have := poiP_nonneg m (mul_nonneg hn.le hu')
      have := poiP_pos m hpos; positivity) hs.summable, hs.tsum_eq]
    congr 2
    field_simp
    ring
  -- inner integrals are real integrals
  have hexpint : ∀ u : ℝ, |u - r| ≤ R →
      Integrable (fun u' : ℝ => Real.exp (n*(u-r)*(u'-r)/r)) μ := by
    intro u hu
    refine Integrable.mono' (integrable_const (Real.exp c)) (by fun_prop) ?_
    filter_upwards [hbd] with u' hu'
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    apply Real.exp_le_exp.mpr
    have : n*(u-r)*(u'-r)/r = t*((u-r)*(u'-r)) := by rw [htdef]; ring
    rw [this]
    calc t*((u-r)*(u'-r)) ≤ |t*((u-r)*(u'-r))| := le_abs_self _
      _ = t*(abs (u-r) * abs (u'-r)) := by rw [abs_mul, abs_mul, abs_of_pos ht]
      _ ≤ t*(R*R) := by
          apply mul_le_mul_of_nonneg_left _ ht.le
          exact mul_le_mul hu hu' (abs_nonneg _) hR
      _ = t*R^2 := by ring
      _ ≤ c := htR
  have hinner_eq : ∀ u : ℝ, |u - r| ≤ R →
      ∫⁻ u', ENNReal.ofReal (Real.exp (n*(u-r)*(u'-r)/r)) ∂μ =
        ENNReal.ofReal (∫ u', Real.exp (n*(u-r)*(u'-r)/r) ∂μ) := by
    intro u hu
    rw [ofReal_integral_eq_lintegral_ofReal (hexpint u hu)
      (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))]
  -- lower bound
  have hlow : 1 ≤ ∫⁻ u, ∫⁻ u', ENNReal.ofReal (Real.exp (n*(u-r)*(u'-r)/r)) ∂μ ∂μ := by
    calc (1 : ℝ≥0∞) = ∫⁻ _u, 1 ∂μ := by simp
      _ ≤ _ := by
        apply lintegral_mono_ae
        filter_upwards [hbd] with u hu
        rw [hinner_eq u hu]
        have : (1 : ℝ) ≤ ∫ u', Real.exp (n*(u-r)*(u'-r)/r) ∂μ := by
          calc (1 : ℝ) = ∫ u', (1 + (n*(u-r)/r)*(u'-r)) ∂μ := by
                rw [integral_add (integrable_const 1) (hX.const_mul _), integral_const_mul, hEX]
                simp
            _ ≤ _ := by
                apply integral_mono (integrable_const 1 |>.add (hX.const_mul _)) (hexpint u hu)
                intro u'
                have := Real.add_one_le_exp (n*(u-r)*(u'-r)/r)
                calc 1 + n*(u-r)/r*(u'-r) = n*(u-r)*(u'-r)/r + 1 := by ring
                  _ ≤ _ := this
        rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal this
  -- upper bound
  set K := Real.exp c with hK
  have hK1 : 1 ≤ K := Real.one_le_exp hc.le
  have hup : ∫⁻ u, ∫⁻ u', ENNReal.ofReal (Real.exp (n*(u-r)*(u'-r)/r)) ∂μ ∂μ ≤
      ENNReal.ofReal (1 + K*t^2*v^2) := by
    have hinner : ∀ᵐ u ∂μ, ∫⁻ u', ENNReal.ofReal (Real.exp (n*(u-r)*(u'-r)/r)) ∂μ ≤
        ENNReal.ofReal (1 + K*t^2*v*(u-r)^2) := by
      filter_upwards [hbd] with u hu
      rw [hinner_eq u hu]
      apply ENNReal.ofReal_le_ofReal
      have hI : Integrable (fun u' : ℝ => 1 + (t*(u-r))*(u'-r) + (K*t^2*(u-r)^2)*(u'-r)^2) μ :=
        ((integrable_const 1).add (hX.const_mul _)).add (hX2.const_mul _)
      calc ∫ u', Real.exp (n*(u-r)*(u'-r)/r) ∂μ
          ≤ ∫ u', (1 + (t*(u-r))*(u'-r) + (K*t^2*(u-r)^2)*(u'-r)^2) ∂μ := by
            apply integral_mono_ae (hexpint u hu) hI
            filter_upwards [hbd] with u' hu'
            have e1 : n*(u-r)*(u'-r)/r = t*((u-r)*(u'-r)) := by rw [htdef]; ring
            rw [e1]
            set y := t*((u-r)*(u'-r))
            have hy : |y| ≤ c := by
              calc |y| = t*(abs (u-r) * abs (u'-r)) := by rw [abs_mul, abs_mul, abs_of_pos ht]
                _ ≤ t*(R*R) := by
                    apply mul_le_mul_of_nonneg_left _ ht.le
                    exact mul_le_mul hu hu' (abs_nonneg _) hR
                _ = t*R^2 := by ring
                _ ≤ c := htR
            have h1 := exp_le_quad y
            have h2 : Real.exp |y| ≤ K := Real.exp_le_exp.mpr hy
            have h3 : y^2 * Real.exp |y| ≤ y^2 * K := mul_le_mul_of_nonneg_left h2 (sq_nonneg _)
            calc Real.exp y ≤ 1 + y + y^2*K := by linarith
              _ = _ := by rw [show y = t*((u-r)*(u'-r)) from rfl]; ring
        _ = 1 + K*t^2*v*(u-r)^2 := by
            have i1 : Integrable (fun u' : ℝ => 1 + t*(u-r)*(u'-r)) μ :=
              (integrable_const 1).add (hX.const_mul _)
            have i2 : Integrable (fun u' : ℝ => K*t^2*(u-r)^2*(u'-r)^2) μ := hX2.const_mul _
            rw [integral_add (f := fun u' : ℝ => 1 + t*(u-r)*(u'-r))
              (g := fun u' : ℝ => K*t^2*(u-r)^2*(u'-r)^2) i1 i2,
              integral_add (f := fun _ : ℝ => (1:ℝ)) (g := fun u' : ℝ => t*(u-r)*(u'-r))
                (integrable_const 1) (hX.const_mul _),
              integral_const_mul (t*(u-r)) (fun u' : ℝ => u'-r),
              integral_const_mul (K*t^2*(u-r)^2) (fun u' : ℝ => (u'-r)^2), hEX, hEX2]
            simp; ring
    calc ∫⁻ u, ∫⁻ u', ENNReal.ofReal (Real.exp (n*(u-r)*(u'-r)/r)) ∂μ ∂μ
        ≤ ∫⁻ u, ENNReal.ofReal (1 + K*t^2*v*(u-r)^2) ∂μ := lintegral_mono_ae hinner
      _ = ENNReal.ofReal (∫ u, (1 + K*t^2*v*(u-r)^2) ∂μ) := by
          have i3 : Integrable (fun u : ℝ => 1 + K*t^2*v*(u-r)^2) μ :=
            (integrable_const 1).add (hX2.const_mul _)
          rw [ofReal_integral_eq_lintegral_ofReal i3]
          filter_upwards with u
          have : 0 ≤ v := integral_nonneg (fun u => sq_nonneg (u - r))
          positivity
      _ = ENNReal.ofReal (1 + K*t^2*v^2) := by
          rw [integral_add (f := fun _ : ℝ => (1:ℝ)) (g := fun u : ℝ => K*t^2*v*(u-r)^2)
            (integrable_const 1) (hX2.const_mul _),
            integral_const_mul (K*t^2*v) (fun u : ℝ => (u-r)^2), hEX2]
          simp; ring_nf
  have hchi : chiSquare (scalarPoissonMixture n μ) (poissonMeasure (Real.toNNReal (n*r))) =
      onePlusChiSquare (scalarPoissonMixture n μ) (poissonMeasure (Real.toNNReal (n*r))) - 1 := rfl
  refine ⟨?_, ?_⟩
  · rw [hchi, hident, add_tsub_cancel_of_le hlow]
  · rw [hchi, hident]
    have hv : 0 ≤ v := integral_nonneg (fun u => sq_nonneg (u - r))
    calc _ ≤ ENNReal.ofReal (1 + K*t^2*v^2) - 1 := tsub_le_tsub_right hup 1
      _ = ENNReal.ofReal (K*t^2*v^2) := by
          rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one,
            ENNReal.add_sub_cancel_left ENNReal.one_ne_top]
      _ = _ := by
          congr 1; rw [htdef]; field_simp





noncomputable def poiD1 (m : ℕ) (x : ℝ) : ℝ := (if m = 0 then 0 else poiP (m-1) x) - poiP m x
noncomputable def poiD2 (m : ℕ) (x : ℝ) : ℝ := (if m = 0 then 0 else poiD1 (m-1) x) - poiD1 m x

lemma hasDerivAt_poiP (m : ℕ) (x : ℝ) : HasDerivAt (poiP m) (poiD1 m x) x := by
  unfold poiD1
  cases m with
  | zero =>
    have e : poiP 0 = fun y => Real.exp (-y) := by funext y; simp [poiP]
    rw [e]
    have := (Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)
    refine this.congr_deriv ?_
    simp
  | succ k =>
    simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel]
    have h1 := ((Real.hasDerivAt_exp (-x)).comp x (hasDerivAt_neg x)).mul (hasDerivAt_pow (k+1) x)
    have h2 := h1.div_const ((k+1).factorial : ℝ)
    have h3 : HasDerivAt (poiP (k+1)) ((Real.exp (-x) * -1 * x ^ (k + 1) +
        (Real.exp ∘ Neg.neg) x * (((k + 1 : ℕ) : ℝ) * x ^ (k + 1 - 1))) / ((k+1).factorial : ℝ)) x := h2
    refine h3.congr_deriv ?_
    unfold poiP
    have hk : ((k+1).factorial : ℝ) = (k+1) * (k.factorial : ℝ) := by
      rw [Nat.factorial_succ]; push_cast; ring
    have hk0 : (k.factorial : ℝ) ≠ 0 := by positivity
    simp only [Function.comp_apply, Nat.add_sub_cancel]
    rw [hk]; field_simp; push_cast; ring

lemma hasDerivAt_poiD1 (m : ℕ) (x : ℝ) : HasDerivAt (poiD1 m) (poiD2 m x) x := by
  unfold poiD2
  have key : HasDerivAt (fun y => (if m = 0 then (0:ℝ) else poiP (m-1) y) - poiP m y)
      ((if m = 0 then 0 else poiD1 (m-1) x) - poiD1 m x) x := by
    by_cases h : m = 0
    · subst h
      simp only [if_true]
      exact (hasDerivAt_const x (0:ℝ)).sub (hasDerivAt_poiP 0 x)
    · simp only [h, if_false]
      exact (hasDerivAt_poiP (m-1) x).sub (hasDerivAt_poiP m x)
  exact key

lemma shift_bound (a : ℕ → ℝ) (N : ℕ) :
    ∑ m ∈ Finset.range N, |(if m = 0 then 0 else a (m-1)) - a m| ≤ 2 * ∑ m ∈ Finset.range N, |a m| := by
  have h1 : ∑ m ∈ Finset.range N, |(if m = 0 then 0 else a (m-1)) - a m| ≤
      ∑ m ∈ Finset.range N, |(if m = 0 then 0 else a (m-1))| + ∑ m ∈ Finset.range N, |a m| := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum (fun m _ => abs_sub _ _)
  have h2 : ∑ m ∈ Finset.range N, |(if m = 0 then (0:ℝ) else a (m-1))| ≤ ∑ m ∈ Finset.range N, |a m| := by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ', Finset.sum_range_succ]
      simp only [Nat.succ_ne_zero, if_false, Nat.add_sub_cancel, if_true, abs_zero, add_zero]
      have : ∑ m ∈ Finset.range N, |a m| ≤ ∑ m ∈ Finset.range N, |a m| + |a N| := by
        linarith [abs_nonneg (a N)]
      exact this
  linarith

lemma poiP_partial_le_one (x : ℝ) (hx : 0 ≤ x) (N : ℕ) :
    ∑ m ∈ Finset.range N, poiP m x ≤ 1 := by
  have h := hasSum_one_poissonMeasure (Real.toNNReal x)
  rw [Real.coe_toNNReal _ hx] at h
  exact sum_le_hasSum (Finset.range N) (fun m _ => poiP_nonneg m hx) h

lemma poiP_le_one (m : ℕ) (x : ℝ) (hx : 0 ≤ x) : poiP m x ≤ 1 := by
  have := poiP_partial_le_one x hx (m+1)
  rw [Finset.sum_range_succ] at this
  have : 0 ≤ ∑ k ∈ Finset.range m, poiP k x := Finset.sum_nonneg (fun k _ => poiP_nonneg k hx)
  linarith

lemma poiD2_sum_le (x : ℝ) (hx : 0 ≤ x) (N : ℕ) : ∑ m ∈ Finset.range N, |poiD2 m x| ≤ 4 := by
  have h1 := shift_bound (fun m => poiD1 m x) N
  have h2 := shift_bound (fun m => poiP m x) N
  have h3 := poiP_partial_le_one x hx N
  have h4 : ∑ m ∈ Finset.range N, |poiP m x| = ∑ m ∈ Finset.range N, poiP m x :=
    Finset.sum_congr rfl (fun m _ => abs_of_nonneg (poiP_nonneg m hx))
  unfold poiD2
  have h1' : ∑ m ∈ Finset.range N, |(if m = 0 then 0 else poiD1 (m-1) x) - poiD1 m x| ≤
      2 * ∑ m ∈ Finset.range N, |poiD1 m x| := h1
  unfold poiD1 at h1' ⊢
  linarith

/-- Second-order comparison: φ(0)=φ'(0)=0 and φ'' ≤ K on [0,1] give φ(1) ≤ K/2. -/
lemma taylor_two (φ φ' φ'' : ℝ → ℝ) (K : ℝ) (h1 : ∀ t, HasDerivAt φ (φ' t) t)
    (h2 : ∀ t, HasDerivAt φ' (φ'' t) t) (h0 : φ 0 = 0) (h0' : φ' 0 = 0)
    (hK : ∀ t ∈ Set.Icc (0:ℝ) 1, φ'' t ≤ K) : φ 1 ≤ K / 2 := by
  have hdχ : ∀ t, HasDerivAt (fun t => φ' t - K * t) (φ'' t - K) t := by
    intro t
    exact ((h2 t).sub ((hasDerivAt_id t).const_mul K)).congr_deriv (by simp)
  have hχ : AntitoneOn (fun t => φ' t - K * t) (Set.Icc 0 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact (fun t _ => (hdχ t).continuousAt.continuousWithinAt)
    · exact (fun t _ => (hdχ t).differentiableAt.differentiableWithinAt)
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hdχ t).deriv]
      have := hK t (Set.Ioo_subset_Icc_self ht)
      linarith
  have hψ : AntitoneOn (fun t => φ t - K * t^2 / 2) (Set.Icc 0 1) := by
    have hd : ∀ t, HasDerivAt (fun t => φ t - K * t^2 / 2) (φ' t - K * t) t := by
      intro t
      have := (h1 t).sub (((hasDerivAt_pow 2 t).const_mul K).div_const 2)
      refine this.congr_deriv ?_
      simp; ring
    apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
    · exact (fun t _ => (hd t).continuousAt.continuousWithinAt)
    · exact (fun t _ => (hd t).differentiableAt.differentiableWithinAt)
    · intro t ht
      rw [interior_Icc] at ht
      rw [(hd t).deriv]
      have := hχ (Set.left_mem_Icc.mpr zero_le_one) (Set.Ioo_subset_Icc_self ht) ht.1.le
      simp only [h0', mul_zero, sub_zero] at this
      exact this
  have := hψ (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one) zero_le_one
  simp only [h0] at this
  linarith

lemma poi_taylor_sum (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (N : ℕ) :
    ∑ m ∈ Finset.range N, |poiP m x - poiP m y - poiD1 m y * (x - y)| ≤ 2 * (x - y)^2 := by
  set h := x - y with hh
  set σ : ℕ → ℝ := fun m => if 0 ≤ poiP m x - poiP m y - poiD1 m y * h then 1 else -1 with hσ
  have hσabs : ∀ m, σ m * (poiP m x - poiP m y - poiD1 m y * h) = |poiP m x - poiP m y - poiD1 m y * h| := by
    intro m
    simp only [hσ]
    split_ifs with hc
    · rw [abs_of_nonneg hc]; ring
    · rw [abs_of_neg (lt_of_not_ge hc)]; ring
  have hσle : ∀ m, ∀ z : ℝ, σ m * z ≤ |z| := by
    intro m z; simp only [hσ]; split_ifs
    · rw [one_mul]; exact le_abs_self z
    · rw [neg_one_mul]; exact neg_le_abs z
  have hg : ∀ t : ℝ, HasDerivAt (fun t => y + t * h) h t := by
    intro t
    exact (((hasDerivAt_id t).mul_const h).const_add y).congr_deriv (by simp)
  let φ : ℝ → ℝ := fun t => ∑ m ∈ Finset.range N,
    σ m * (poiP m (y + t * h) - poiP m y - t * h * poiD1 m y)
  let φ' : ℝ → ℝ := fun t => ∑ m ∈ Finset.range N,
    σ m * (poiD1 m (y + t * h) * h - h * poiD1 m y)
  let φ'' : ℝ → ℝ := fun t => ∑ m ∈ Finset.range N, σ m * (poiD2 m (y + t * h) * h * h)
  have d1 : ∀ t, HasDerivAt φ (φ' t) t := by
    intro t
    apply HasDerivAt.fun_sum
    intro m _
    have a := (hasDerivAt_poiP m (y + t * h)).comp t (hg t)
    have b := (((hasDerivAt_id t).mul_const h).mul_const (poiD1 m y))
    exact (((a.sub (hasDerivAt_const t (poiP m y))).sub b).const_mul (σ m)).congr_deriv (by simp)
  have d2 : ∀ t, HasDerivAt φ' (φ'' t) t := by
    intro t
    apply HasDerivAt.fun_sum
    intro m _
    have a := ((hasDerivAt_poiD1 m (y + t * h)).comp t (hg t)).mul_const h
    exact ((a.sub (hasDerivAt_const t (h * poiD1 m y))).const_mul (σ m)).congr_deriv (by simp)
  have h0 : φ 0 = 0 := by simp [φ]
  have h0' : φ' 0 = 0 := by
    simp only [φ', zero_mul, add_zero]
    apply Finset.sum_eq_zero; intro m _; ring
  have hK : ∀ t ∈ Set.Icc (0:ℝ) 1, φ'' t ≤ 4 * h^2 := by
    intro t ht
    have hs : 0 ≤ y + t * h := by
      have : y + t * h = (1 - t) * y + t * x := by rw [hh]; ring
      rw [this]; have := ht.1; have := ht.2; nlinarith
    calc φ'' t = ∑ m ∈ Finset.range N, h^2 * (σ m * poiD2 m (y + t * h)) := by
            simp only [φ'']; apply Finset.sum_congr rfl; intro m _; ring
      _ ≤ ∑ m ∈ Finset.range N, h^2 * |poiD2 m (y + t * h)| := by
            apply Finset.sum_le_sum; intro m _
            exact mul_le_mul_of_nonneg_left (hσle m _) (sq_nonneg h)
      _ = h^2 * ∑ m ∈ Finset.range N, |poiD2 m (y + t * h)| := by rw [Finset.mul_sum]
      _ ≤ h^2 * 4 := mul_le_mul_of_nonneg_left (poiD2_sum_le _ hs N) (sq_nonneg h)
      _ = 4 * h^2 := by ring
  have := taylor_two φ φ' φ'' (4 * h^2) d1 d2 h0 h0' hK
  have e : φ 1 = ∑ m ∈ Finset.range N, |poiP m x - poiP m y - poiD1 m y * h| := by
    simp only [φ]
    apply Finset.sum_congr rfl; intro m _
    rw [← hσabs m]
    congr 1
    rw [hh]; ring_nf
  linarith





lemma measure_toReal_eq_tsum (M : Measure ℕ) (f : ℕ → ℝ) (hf : ∀ m, 0 ≤ f m) (hs : Summable f)
    (hM : ∀ m, M {m} = ENNReal.ofReal (f m)) (A : Set ℕ) (hA : MeasurableSet A) :
    (M A).toReal = ∑' m, A.indicator f m := by
  rw [← Measure.tsum_indicator_apply_singleton M A hA]
  have e : ∀ m, A.indicator (fun x => M {x}) m = ENNReal.ofReal (A.indicator f m) := by
    intro m; by_cases h : m ∈ A <;> simp [h, hM]
  simp_rw [e]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => Set.indicator_nonneg (fun m _ => hf m) m)
    (hs.indicator A), ENNReal.toReal_ofReal (tsum_nonneg (fun m => Set.indicator_nonneg (fun m _ => hf m) m))]

lemma scalarPoissonMixture_prob (n : ℝ) (μ : Measure ℝ) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (scalarPoissonMixture n μ) := by
  constructor
  unfold scalarPoissonMixture
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  have hmeas : ∀ m : ℕ, Measurable (fun u : ℝ => poissonMeasure (Real.toNNReal (n * u)) {m}) := by
    intro m
    simp only [poissonMeasure_singleton]
    apply ENNReal.measurable_ofReal.comp
    apply Measurable.div_const
    apply Measurable.mul
    · exact Real.measurable_exp.comp (by fun_prop)
    · exact (by fun_prop : Measurable fun u : ℝ => ((Real.toNNReal (n * u) : ℝ)) ^ m)
  rw [← lintegral_tsum (fun m => (hmeas m).aemeasurable)]
  have : ∀ u : ℝ, ∑' m : ℕ, poissonMeasure (Real.toNNReal (n * u)) {m} = 1 := by
    intro u
    have h := Measure.tsum_indicator_apply_singleton
      (poissonMeasure (Real.toNNReal (n * u))) Set.univ MeasurableSet.univ
    simp only [Set.indicator_univ, measure_univ] at h
    exact h
  simp [this]

theorem poi_p9 (μ : Measure ℝ) (n : ℝ) (hμ : NonnegativeSecondMomentLaw μ) (hn : 0 ≤ n) :
    IsProbabilityMeasure (scalarPoissonMixture n μ) ∧
      MarkovChainCLT.tvDist (scalarPoissonMixture n μ)
        (poissonMeasure (Real.toNNReal (n*scalarMean μ))) ≤ n^2*scalarVariance μ := by
  obtain ⟨hprob, hnn, hsq⟩ := hμ
  have hPprob := scalarPoissonMixture_prob n μ
  refine ⟨hPprob, ?_⟩
  set r := scalarMean μ with hrdef
  set v := scalarVariance μ with hvdef
  have hr0 : 0 ≤ r := integral_nonneg_of_ae hnn
  have hnr : 0 ≤ n * r := mul_nonneg hn hr0
  have hid : Integrable (fun u : ℝ => u) μ := integrable_id_of_sq μ hsq
  have hX : Integrable (fun u : ℝ => u - r) μ := hid.sub (integrable_const r)
  have hX2 : Integrable (fun u : ℝ => (u - r)^2) μ := by
    refine Integrable.mono' ((hsq.const_mul 2).add (integrable_const (2*r^2)))
      (by fun_prop) ?_
    filter_upwards with u
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (sq_nonneg (u-r))]
    nlinarith [sq_nonneg (u + r)]
  have hEX : ∫ u, (u - r) ∂μ = 0 := by
    rw [integral_sub hid (integrable_const r), integral_const]; simp [hrdef, scalarMean]
  have hEX2 : ∫ u, (u - r)^2 ∂μ = v := rfl
  have hv0 : 0 ≤ v := integral_nonneg (fun u => sq_nonneg (u - r))
  -- the Poisson probabilities
  have hPi : ∀ m : ℕ, Integrable (fun u : ℝ => poiP m (n*u)) μ := by
    intro m
    refine Integrable.mono' (integrable_const (1:ℝ))
      ((continuous_poiP m).comp (continuous_const.mul continuous_id)).aestronglyMeasurable ?_
    filter_upwards [hnn] with u hu
    have h0 := poiP_nonneg m (mul_nonneg hn hu)
    rw [Real.norm_eq_abs, abs_of_nonneg h0]
    exact poiP_le_one m _ (mul_nonneg hn hu)
  set p : ℕ → ℝ := fun m => ∫ u, poiP m (n*u) ∂μ with hpdef
  set q : ℕ → ℝ := fun m => poiP m (n*r) with hqdef
  have hp0 : ∀ m, 0 ≤ p m := fun m => integral_nonneg_of_ae (by
    filter_upwards [hnn] with u hu; exact poiP_nonneg m (mul_nonneg hn hu))
  have hq0 : ∀ m, 0 ≤ q m := fun m => poiP_nonneg m hnr
  have hps : Summable p := by
    apply summable_of_sum_range_le hp0 (c := 1)
    intro N
    rw [hpdef]; dsimp only
    rw [← integral_finsetSum _ (fun m _ => hPi m)]
    calc ∫ u, ∑ m ∈ Finset.range N, poiP m (n*u) ∂μ ≤ ∫ _u, (1:ℝ) ∂μ := by
          apply integral_mono_ae (integrable_finsetSum _ (fun m _ => hPi m)) (integrable_const 1)
          filter_upwards [hnn] with u hu
          exact poiP_partial_le_one _ (mul_nonneg hn hu) N
      _ = 1 := by simp
  have hqs : Summable q := summable_of_sum_range_le hq0 (poiP_partial_le_one _ hnr)
  have hPm : ∀ m, scalarPoissonMixture n μ {m} = ENNReal.ofReal (p m) := by
    intro m
    rw [mixture_singleton n hn μ hnn m, hpdef]; dsimp only
    rw [ofReal_integral_eq_lintegral_ofReal (hPi m)]
    filter_upwards [hnn] with u hu; exact poiP_nonneg m (mul_nonneg hn hu)
  have hQm : ∀ m, poissonMeasure (Real.toNNReal (n*r)) {m} = ENNReal.ofReal (q m) :=
    fun m => poisson_singleton_eq m hnr
  have hPA := measure_toReal_eq_tsum _ p hp0 hps hPm
  have hQA := measure_toReal_eq_tsum _ q hq0 hqs hQm
  have hp1 : ∑' m, p m = 1 := by
    have := hPA Set.univ MeasurableSet.univ; simp at this; linarith
  have hq1 : ∑' m, q m = 1 := by
    have := hQA Set.univ MeasurableSet.univ; simp at this; linarith
  set d : ℕ → ℝ := fun m => p m - q m with hddef
  have hds : Summable d := hps.sub hqs
  have hdabs : Summable (fun m => |d m|) := by
    refine Summable.of_nonneg_of_le (fun m => abs_nonneg _) (fun m => ?_) (hps.add hqs)
    simp only [hddef]
    rw [abs_le]; constructor <;> linarith [hp0 m, hq0 m]
  -- the key ℓ1 bound
  have hl1 : ∑' m, |d m| ≤ 2 * (n^2 * v) := by
    apply Real.tsum_le_of_sum_range_le (fun m => abs_nonneg _)
    intro N
    have hR : ∀ m, Integrable (fun u : ℝ => poiP m (n*u) - poiP m (n*r) - poiD1 m (n*r) * (n*u - n*r)) μ := by
      intro m
      have : Integrable (fun u : ℝ => (poiD1 m (n*r) * n) * (u - r)) μ := hX.const_mul _
      refine ((hPi m).sub (integrable_const _)).sub (this.congr ?_)
      filter_upwards with u; ring
    have hdm : ∀ m, d m = ∫ u, (poiP m (n*u) - poiP m (n*r) - poiD1 m (n*r) * (n*u - n*r)) ∂μ := by
      intro m
      have e1 : ∫ u, (poiD1 m (n*r) * (n*u - n*r)) ∂μ = 0 := by
        have : (fun u : ℝ => poiD1 m (n*r) * (n*u - n*r)) = fun u => (poiD1 m (n*r) * n) * (u - r) := by
          funext u; ring
        rw [this, integral_const_mul, hEX, mul_zero]
      have hlin : Integrable (fun u : ℝ => poiD1 m (n*r) * (n*u - n*r)) μ :=
        (hX.const_mul (poiD1 m (n*r) * n)).congr (Filter.Eventually.of_forall (fun u => by simp only; ring))
      rw [integral_sub (f := fun u : ℝ => poiP m (n*u) - poiP m (n*r))
        (g := fun u : ℝ => poiD1 m (n*r) * (n*u - n*r)) ((hPi m).sub (integrable_const _)) hlin, e1,
        integral_sub (f := fun u : ℝ => poiP m (n*u)) (g := fun _ : ℝ => poiP m (n*r))
          (hPi m) (integrable_const _)]
      simp [hddef, hpdef, hqdef]
    calc ∑ m ∈ Finset.range N, |d m|
        ≤ ∑ m ∈ Finset.range N, ∫ u, |poiP m (n*u) - poiP m (n*r) - poiD1 m (n*r) * (n*u - n*r)| ∂μ := by
          apply Finset.sum_le_sum; intro m _
          rw [hdm m]; exact abs_integral_le_integral_abs
      _ = ∫ u, ∑ m ∈ Finset.range N, |poiP m (n*u) - poiP m (n*r) - poiD1 m (n*r) * (n*u - n*r)| ∂μ := by
          rw [integral_finsetSum _ (fun m _ => (hR m).abs)]
      _ ≤ ∫ u, 2 * n^2 * (u - r)^2 ∂μ := by
          apply integral_mono_ae (integrable_finsetSum _ (fun m _ => (hR m).abs)) (hX2.const_mul _)
          filter_upwards [hnn] with u hu
          have := poi_taylor_sum (n*u) (n*r) (mul_nonneg hn hu) hnr N
          calc _ ≤ 2 * (n*u - n*r)^2 := this
            _ = 2 * n^2 * (u-r)^2 := by ring
      _ = 2 * (n^2 * v) := by rw [integral_const_mul, hEX2]; ring
  -- total variation
  unfold MarkovChainCLT.tvDist
  apply csSup_le
  · exact ⟨_, ∅, MeasurableSet.empty, rfl⟩
  rintro x ⟨A, hA, rfl⟩
  rw [hPA A hA, hQA A hA, ← (hps.indicator A).tsum_sub (hqs.indicator A)]
  have e : ∀ m, A.indicator p m - A.indicator q m = A.indicator d m := by
    intro m; by_cases h : m ∈ A <;> simp [h, hddef]
  simp_rw [e]
  have hsum0 : ∑' m, A.indicator d m + ∑' m, Aᶜ.indicator d m = 0 := by
    rw [← (hds.indicator A).tsum_add (hds.indicator Aᶜ)]
    simp_rw [Set.indicator_self_add_compl_apply]
    rw [hddef]; dsimp only
    rw [hps.tsum_sub hqs, hp1, hq1, sub_self]
  have hA1 : |∑' m, A.indicator d m| ≤ ∑' m, |A.indicator d m| := by
    have := norm_tsum_le_tsum_norm (f := fun m => A.indicator d m)
      (hdabs.of_nonneg_of_le (fun m => abs_nonneg _) (fun m => by
        by_cases h : m ∈ A <;> simp [h]))
    simpa [Real.norm_eq_abs] using this
  have hA2 : |∑' m, Aᶜ.indicator d m| ≤ ∑' m, |Aᶜ.indicator d m| := by
    have := norm_tsum_le_tsum_norm (f := fun m => Aᶜ.indicator d m)
      (hdabs.of_nonneg_of_le (fun m => abs_nonneg _) (fun m => by
        by_cases h : m ∈ A <;> simp [h]))
    simpa [Real.norm_eq_abs] using this
  have hsplit : ∑' m, |A.indicator d m| + ∑' m, |Aᶜ.indicator d m| = ∑' m, |d m| := by
    rw [← Summable.tsum_add]
    · congr 1; funext m; by_cases h : m ∈ A <;> simp [h]
    · exact hdabs.of_nonneg_of_le (fun m => abs_nonneg _) (fun m => by by_cases h : m ∈ A <;> simp [h])
    · exact hdabs.of_nonneg_of_le (fun m => abs_nonneg _) (fun m => by by_cases h : m ∈ A <;> simp [h])
  have heq : |∑' m, Aᶜ.indicator d m| = |∑' m, A.indicator d m| := by
    rw [show ∑' m, Aᶜ.indicator d m = -∑' m, A.indicator d m by linarith, abs_neg]
  linarith


end IdentityTesting39.ExactRadius

open IdentityTesting39.ExactRadius

theorem solution (μ : Measure ℝ) (n : ℝ) (hμ : NonnegativeSecondMomentLaw μ) (hn : 0 ≤ n) :
    IsProbabilityMeasure (scalarPoissonMixture n μ) ∧
      MarkovChainCLT.tvDist (scalarPoissonMixture n μ)
        (poissonMeasure (Real.toNNReal (n*scalarMean μ))) ≤ n^2*scalarVariance μ :=
  poi_p9 μ n hμ hn
