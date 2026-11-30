-- Prove2me | solution 1 for HitRunGaps.Spectral.KV.smooth_ipi
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T00:00:15.709847+00:00
-- url     : https://prove2.me/submissions/41ec916a-d33c-4c26-8e15-fd85e4c2e5ac

import Definitions.hex_21.hex_ab.Def_HitRunGaps_Spectral_KV_Cert
import Theorems.hex_22.hex_30.Thm_HitRunGaps_Spectral_KV_smooth_mem_H1

open MeasureTheory HitRunGaps.Spectral HitRunGaps.Spectral.KV Set
open scoped ENNReal
noncomputable section
namespace KVAux_smooth_ipi

lemma S_eq {n : ℕ} (K : Set (Space n)) (c : Space n) :
    (fun x => x - c) '' K = (fun v => v + c) ⁻¹' K := by
  ext v; constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro hv; exact ⟨v + c, hv, by simp⟩

lemma gaugeAt_def' {n : ℕ} (K : Set (Space n)) (c y : Space n) :
    gaugeAt K c y = gauge ((fun v => v + c) ⁻¹' K) (y - c) := by
  rw [gaugeAt, S_eq]

section
variable {n : ℕ} {K : Set (Space n)} {c : Space n} {r : ℝ}

lemma S_open (hopen : IsOpen K) : IsOpen ((fun v => v + c) ⁻¹' K) :=
  hopen.preimage (continuous_id.add continuous_const)

lemma S_conv (hconv : Convex ℝ K) : Convex ℝ ((fun v => v + c) ⁻¹' K) := by
  have := hconv.translate_preimage_right c
  simpa [add_comm] using this

lemma S_ball (hball : Metric.ball c r ⊆ K) : Metric.ball (0 : Space n) r ⊆ (fun v => v + c) ⁻¹' K := by
  intro v hv
  apply hball
  simpa [Metric.mem_ball, dist_eq_norm] using hv

lemma S_nhds (hr : 0 < r) (hball : Metric.ball c r ⊆ K) :
    (fun v => v + c) ⁻¹' K ∈ nhds (0 : Space n) :=
  Filter.mem_of_superset (Metric.ball_mem_nhds 0 hr) (S_ball hball)

lemma p_nonneg (y : Space n) : 0 ≤ gaugeAt K c y := gauge_nonneg _

lemma p_cont (hconv : Convex ℝ K) (hr : 0 < r) (hball : Metric.ball c r ⊆ K) :
    Continuous (gaugeAt K c) := by
  have h := continuous_gauge (S_conv (c := c) hconv) (S_nhds hr hball)
  have : gaugeAt K c = fun y => gauge ((fun v => v + c) ⁻¹' K) (y - c) := by
    funext y; exact gaugeAt_def' K c y
  rw [this]; exact h.comp (continuous_id.sub continuous_const)

lemma p_scale {t : ℝ} (ht : 0 ≤ t) (y : Space n) :
    gaugeAt K c (c + t • (y - c)) = t * gaugeAt K c y := by
  rw [gaugeAt_def', gaugeAt_def']
  simp only [add_sub_cancel_left]
  rw [gauge_smul_of_nonneg ht, smul_eq_mul]

lemma p_lt_one_iff (hopen : IsOpen K) (hconv : Convex ℝ K) (hr : 0 < r)
    (hball : Metric.ball c r ⊆ K) (y : Space n) : gaugeAt K c y < 1 ↔ y ∈ K := by
  rw [gaugeAt_def']
  have h0 : (0 : Space n) ∈ (fun v => v + c) ⁻¹' K := S_ball hball (Metric.mem_ball_self hr)
  have := setOfPred_gauge_lt_one_eq_self_of_isOpen (S_conv (c := c) hconv) h0 (S_open hopen)
  have h2 := Set.ext_iff.1 this (y - c)
  simpa using h2

lemma p_lt_iff (hopen : IsOpen K) (hconv : Convex ℝ K) (hr : 0 < r)
    (hball : Metric.ball c r ⊆ K) {t : ℝ} (ht : 0 < t) (y : Space n) :
    gaugeAt K c y < t ↔ c + t⁻¹ • (y - c) ∈ K := by
  rw [← p_lt_one_iff hopen hconv hr hball, p_scale (inv_nonneg.2 ht.le)]
  rw [inv_mul_lt_iff₀ ht, mul_one]

lemma p_norm (hopen : IsOpen K) (hconv : Convex ℝ K) (hr : 0 < r)
    (hball : Metric.ball c r ⊆ K) {D : ℝ} (hD : K ⊆ Metric.closedBall c D)
    {t : ℝ} (ht : 0 < t) {y : Space n} (hy : gaugeAt K c y < t) : ‖y - c‖ ≤ t * D := by
  have h := hD ((p_lt_iff hopen hconv hr hball ht y).1 hy)
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.2 ht)] at h
  rwa [inv_mul_le_iff₀ ht] at h

end

lemma lint_scale {n : ℕ} (c : Space n) {t : ℝ} (ht : 0 < t) (F : Space n → ℝ≥0∞) :
    ∫⁻ y, F (c + t • (y - c)) = ENNReal.ofReal (t ^ n)⁻¹ * ∫⁻ x, F x := by
  have h1 : ∫⁻ y, F (c + t • (y - c)) = ∫⁻ w, F (c + t • w) :=
    lintegral_sub_right_eq_self (fun w => F (c + t • w)) c
  have h2 : ∫⁻ w, F (c + t • w) = ∫⁻ w, F (c + w) ∂(Measure.map (t • ·) volume) := by
    rw [show (fun w : Space n => t • w) = (Homeomorph.smulOfNeZero t ht.ne').toMeasurableEquiv from rfl]
    rw [lintegral_map_equiv]
    rfl
  rw [h1, h2, Measure.map_addHaar_smul volume ht.ne', lintegral_smul_measure,
    lintegral_add_left_eq_self (fun w => F w) c, finrank_euclideanSpace_fin]
  congr 1
  rw [abs_of_pos (inv_pos.2 (pow_pos ht n))]

lemma sum_sq_eq_norm_sq {n : ℕ} (L : Space n →L[ℝ] ℝ) :
    ∑ i, (L (EuclideanSpace.single i 1)) ^ 2 = ‖L‖ ^ 2 := by
  set w := (InnerProductSpace.toDual ℝ (Space n)).symm L
  have hw : ‖w‖ = ‖L‖ := by simp [w]
  have hi : ∀ i, L (EuclideanSpace.single i 1) = w i := by
    intro i
    rw [← InnerProductSpace.toDual_symm_apply, EuclideanSpace.inner_single_right]; simp [w]
  simp_rw [hi]; rw [← hw, EuclideanSpace.real_norm_sq_eq]

lemma ofReal_norm_sq_L2 {n : ℕ} {K : Set (Space n)} (f : L2 K) :
    ENNReal.ofReal (‖f‖ ^ 2) = ∫⁻ x in K, ENNReal.ofReal ((f x) ^ 2) := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def,
    ofReal_integral_eq_lintegral_ofReal (L2.integrable_inner f f)]
  · congr 1; funext x; simp [sq]
  · exact Filter.Eventually.of_forall (fun x => by simp; positivity)

lemma var_le {n : ℕ} {K : Set (Space n)} {P : ℝ} (hP : poincare K ≤ ENNReal.ofReal P)
    (u : H1 K) : variance u.val ≤ ENNReal.ofReal P * scalarEnergy u := by
  set S := {C : ENNReal | ∀ f : H1 K, variance f.val ≤ C * scalarEnergy f}
  have hE : scalarEnergy u ≠ ⊤ := by
    unfold scalarEnergy; exact ENNReal.sum_ne_top.2 (fun i _ => ENNReal.ofReal_ne_top)
  have hne : Nonempty S := by
    by_contra h
    have : S = ∅ := Set.not_nonempty_iff_eq_empty.1 (fun ⟨x, hx⟩ => h ⟨⟨x, hx⟩⟩)
    have h2 : poincare K = ⊤ := by
      unfold poincare; change sInf S = ⊤; rw [this, sInf_empty]
    rw [h2] at hP; exact ENNReal.ofReal_ne_top (top_le_iff.1 hP)
  have key : variance u.val ≤ poincare K * scalarEnergy u := by
    unfold poincare
    rw [sInf_eq_iInf', ENNReal.iInf_mul' (fun h => absurd h hE) (fun _ => hne)]
    exact le_iInf (fun C => C.2 u)
  exact key.trans (mul_le_mul_left hP _)

lemma poinc_C1 {n : ℕ} {K : Set (Space n)} (hopen : IsOpen K) (hbdd : Bornology.IsBounded K)
    {P : ℝ} (hP : poincare K ≤ ENNReal.ofReal P) (G : Space n → ℝ) (hG : ContDiff ℝ 1 G) :
    ∫⁻ x in K, ENNReal.ofReal ((G x - (volume K).toReal⁻¹ * ∫ x in K, G x) ^ 2) ≤
      ENNReal.ofReal P * ∫⁻ x in K, ENNReal.ofReal (‖fderiv ℝ G x‖ ^ 2) := by
  obtain ⟨u, hval, hgrad⟩ := smooth_mem_H1 hopen hbdd G hG
  have h1 := var_le hP u
  have h2 : variance u.val =
      ∫⁻ x in K, ENNReal.ofReal ((G x - (volume K).toReal⁻¹ * ∫ x in K, G x) ^ 2) := by
    unfold variance
    simp only
    rw [integral_congr_ae hval]
    apply lintegral_congr_ae
    filter_upwards [hval] with x hx
    rw [hx]
  have hcont : Continuous (fderiv ℝ G) := hG.continuous_fderiv one_ne_zero
  have h3 : scalarEnergy u ≤ ∫⁻ x in K, ENNReal.ofReal (‖fderiv ℝ G x‖ ^ 2) := by
    unfold scalarEnergy
    have e1 : ∀ i, ENNReal.ofReal (‖u.grad i‖ ^ 2) =
        ∫⁻ x in K, ENNReal.ofReal ((fderiv ℝ G x (EuclideanSpace.single i 1)) ^ 2) := by
      intro i
      rw [ofReal_norm_sq_L2]
      apply lintegral_congr_ae
      filter_upwards [hgrad i] with x hx
      rw [hx]; rfl
    simp_rw [e1]
    rw [← lintegral_finsetSum']
    · apply lintegral_mono
      intro x
      simp only
      rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _), sum_sq_eq_norm_sq]
    · intro i _
      apply Measurable.aemeasurable
      apply Measurable.ennreal_ofReal
      apply Continuous.measurable
      fun_prop
  rw [← h2]
  exact h1.trans (by gcongr)

lemma lint_cs {β : Type*} [MeasurableSpace β] (μ : Measure β) {f g : β → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    (∫⁻ a, f a * g a ∂μ) ^ 2 ≤ (∫⁻ a, f a ^ 2 ∂μ) * ∫⁻ a, g a ^ 2 ∂μ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two hf hg
  simp only [Pi.mul_apply, ENNReal.rpow_two] at h
  calc (∫⁻ a, f a * g a ∂μ) ^ 2
      ≤ ((∫⁻ a, f a ^ 2 ∂μ) ^ (1 / 2 : ℝ) * (∫⁻ a, g a ^ 2 ∂μ) ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ zero_le h 2
    _ = (∫⁻ a, f a ^ 2 ∂μ) * ∫⁻ a, g a ^ 2 ∂μ := by
        rw [mul_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
          ← ENNReal.rpow_mul]
        norm_num

lemma lint_deriv {a b : ℝ} (hab : a ≤ b) {F f : ℝ → ℝ} (hcont : ContinuousOn F (Icc a b))
    (hd : ∀ x ∈ Ioo a b, HasDerivAt F (f x) x) (hpos : ∀ x, 0 ≤ f x) :
    ∫⁻ x in Ioc a b, ENNReal.ofReal (f x) = ENNReal.ofReal (F b - F a) := by
  have hint := intervalIntegral.integrableOn_deriv_of_nonneg hcont hd (fun x _ => hpos x)
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Filter.Eventually.of_forall hpos),
    ← intervalIntegral.integral_of_le hab,
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hab hcont hd
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le hab).2 hint)]

/-- ∫_{q/σ}^1 (tσ - q)^{-1/2} dt = (2/σ) √(σ - q). -/
lemma lint_sing {σ q : ℝ} (hσ : 0 < σ) (hq : q < σ) :
    ∫⁻ t in Ioc (q / σ) 1, ENNReal.ofReal (1 / Real.sqrt (t * σ - q)) =
      ENNReal.ofReal (2 / σ * Real.sqrt (σ - q)) := by
  have hle : q / σ ≤ 1 := by rw [div_le_one hσ]; exact hq.le
  rw [lint_deriv hle (F := fun t => 2 / σ * Real.sqrt (t * σ - q))]
  · congr 1
    simp [div_mul_cancel₀ q hσ.ne']
  · apply Continuous.continuousOn; fun_prop
  · intro t ht
    have hpos : 0 < t * σ - q := by
      have := ht.1; rw [div_lt_iff₀ hσ] at this; linarith
    have h1 : HasDerivAt (fun t => t * σ - q) σ t := by
      simpa using ((hasDerivAt_id t).mul_const σ).sub_const q
    have h2 := (h1.sqrt hpos.ne').const_mul (2 / σ)
    refine h2.congr_deriv ?_
    have : Real.sqrt (t * σ - q) ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    field_simp
  · intro t; positivity

/-- ∫_α^1 (σ - t k)^{-3/2} dt ≤ 2 / (σ √(σ - k)) for 0 ≤ k < σ, 0 ≤ α < 1. -/
lemma lint_hardy1 {σ k α : ℝ} (hσ : 0 < σ) (hk0 : 0 ≤ k) (hk : k < σ) (hα0 : 0 ≤ α)
    (hα1 : α < 1) :
    ∫⁻ t in Ioc α 1, ENNReal.ofReal (1 / ((σ - t * k) * Real.sqrt (σ - t * k))) ≤
      ENNReal.ofReal (2 / (σ * Real.sqrt (σ - k))) := by
  have hsk : 0 < σ - k := by linarith
  rcases hk0.eq_or_lt with h0 | hkpos
  · subst h0
    rw [lint_deriv hα1.le (F := fun t => t * (1 / ((σ - 0) * Real.sqrt (σ - 0))))]
    · apply ENNReal.ofReal_le_ofReal
      simp only [sub_zero]
      have hs : 0 < Real.sqrt σ := Real.sqrt_pos.2 hσ
      rw [← sub_mul]
      have : 1 / (σ * Real.sqrt σ) ≤ 2 / (σ * Real.sqrt σ) := by
        apply div_le_div_of_nonneg_right (by norm_num) (by positivity)
      calc (1 - α) * (1 / (σ * Real.sqrt σ)) ≤ 1 * (1 / (σ * Real.sqrt σ)) := by
            apply mul_le_mul_of_nonneg_right (by linarith) (by positivity)
        _ ≤ 2 / (σ * Real.sqrt σ) := by rw [one_mul]; exact this
    · apply Continuous.continuousOn; fun_prop
    · intro t _
      simpa using (hasDerivAt_id t).mul_const (1 / ((σ - 0) * Real.sqrt (σ - 0)))
    · intro t
      simp only [mul_zero, sub_zero]; positivity
  · have hu : ∀ t ∈ Icc α 1, 0 < σ - t * k := by
      intro t ht
      have : t * k ≤ k := by nlinarith [ht.2]
      linarith
    rw [lint_deriv hα1.le (F := fun t => 2 / k * (Real.sqrt (σ - t * k))⁻¹)]
    · apply ENNReal.ofReal_le_ofReal
      simp only [one_mul]
      set A := Real.sqrt (σ - k)
      set B := Real.sqrt (σ - α * k)
      have hb : 0 < σ - α * k := hu α ⟨le_rfl, hα1.le⟩
      have hA : 0 < A := Real.sqrt_pos.2 hsk
      have hB : 0 < B := Real.sqrt_pos.2 hb
      have hA2 : A ^ 2 = σ - k := Real.sq_sqrt hsk.le
      have hB2 : B ^ 2 = σ - α * k := Real.sq_sqrt hb.le
      -- 2/k (1/A - 1/B) = 2(1-α)/(A B (A+B))
      have key : 2 / k * A⁻¹ - 2 / k * B⁻¹ = 2 * (1 - α) / (A * B * (A + B)) := by
        have hAB : B - A = (1 - α) * k / (A + B) := by
          rw [eq_div_iff (by positivity)]
          nlinarith [hA2, hB2]
        field_simp
        nlinarith [hAB, hA2, hB2]
      rw [key, div_le_div_iff₀ (by positivity) (by positivity)]
      have hBB : σ * (1 - α) ≤ B * (A + B) := by nlinarith [hA2, hB2]
      nlinarith [hBB, mul_pos hA hB]
    · apply ContinuousOn.div continuousOn_const
      · apply Continuous.continuousOn; fun_prop
      · intro t ht; exact (Real.sqrt_pos.2 (hu t ht)).ne'
    · intro t ht
      have hpos := hu t (Ioo_subset_Icc_self ht)
      have h1 : HasDerivAt (fun t => σ - t * k) (-k) t := by
        simpa using ((hasDerivAt_id t).mul_const k).const_sub σ
      have h2 := ((h1.sqrt hpos.ne').inv (Real.sqrt_pos.2 hpos).ne').const_mul (2 / k)
      refine h2.congr_deriv ?_
      have hs := Real.sqrt_pos.2 hpos
      rw [Real.sq_sqrt hpos.le]
      field_simp
    · intro t
      rcases le_or_gt 0 (σ - t * k) with h | h
      · positivity
      · rw [Real.sqrt_eq_zero'.2 h.le]; simp

lemma ftc_sq {n : ℕ} (g : Space n → ℝ) (hg : ContDiff ℝ 1 g) (c y : Space n) {α : ℝ}
    (hα : α ≤ 1) :
    ENNReal.ofReal ((g y - g (c + α • (y - c))) ^ 2) ≤
      (∫⁻ t in Ioc α 1, ENNReal.ofReal (‖fderiv ℝ g (c + t • (y - c))‖ * ‖y - c‖)) ^ 2 := by
  set v := y - c
  have hdiff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hcont : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  have hd : ∀ t : ℝ, HasDerivAt (fun t : ℝ => g (c + t • v)) (fderiv ℝ g (c + t • v) v) t := by
    intro t
    have h1 : HasDerivAt (fun t : ℝ => c + t • v) v t := by
      simpa using ((hasDerivAt_id t).smul_const v).const_add c
    exact (hdiff (c + t • v)).hasFDerivAt.comp_hasDerivAt t h1
  have hc1 : Continuous (fun t : ℝ => fderiv ℝ g (c + t • v) v) := by fun_prop
  have hc2 : Continuous (fun t : ℝ => ‖fderiv ℝ g (c + t • v)‖ * ‖v‖) := by fun_prop
  have hint : ∫ t in α..1, fderiv ℝ g (c + t • v) v = g y - g (c + α • v) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      (hc1.intervalIntegrable _ _)]
    simp [v]
  have habs : |g y - g (c + α • v)| ≤ ∫ t in α..1, ‖fderiv ℝ g (c + t • v)‖ * ‖v‖ := by
    rw [← hint]
    refine (intervalIntegral.abs_integral_le_integral_abs hα).trans ?_
    apply intervalIntegral.integral_mono_on hα (hc1.abs.intervalIntegrable _ _)
      (hc2.intervalIntegrable _ _)
    intro t _
    rw [← Real.norm_eq_abs]
    exact ContinuousLinearMap.le_opNorm _ _
  have hI0 : 0 ≤ ∫ t in α..1, ‖fderiv ℝ g (c + t • v)‖ * ‖v‖ :=
    intervalIntegral.integral_nonneg hα (fun t _ => by positivity)
  have hI : ENNReal.ofReal (∫ t in α..1, ‖fderiv ℝ g (c + t • v)‖ * ‖v‖) =
      ∫⁻ t in Ioc α 1, ENNReal.ofReal (‖fderiv ℝ g (c + t • v)‖ * ‖v‖) := by
    rw [intervalIntegral.integral_of_le hα, ofReal_integral_eq_lintegral_ofReal]
    · exact (hc2.intervalIntegrable α 1).1
    · exact Filter.Eventually.of_forall (fun t => by positivity)
  rw [← hI, ← ENNReal.ofReal_pow hI0]
  apply ENNReal.ofReal_le_ofReal
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) habs 2

lemma alpha_facts {n : ℕ} (hn : 1 ≤ n) :
    0 ≤ 1 - 1 / (2 * (n : ℝ)) ∧ 1 / 2 ≤ 1 - 1 / (2 * (n : ℝ)) ∧ 1 - 1 / (2 * (n : ℝ)) < 1 ∧
      1 / 2 ≤ (1 - 1 / (2 * (n : ℝ))) ^ n := by
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : 1 / (2 * (n : ℝ)) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  have h2 : 0 < 1 / (2 * (n : ℝ)) := by positivity
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  have h3 := one_add_mul_le_pow (a := -(1 / (2 * (n : ℝ)))) (by linarith) n
  have h4 : (n : ℝ) * -(1 / (2 * (n : ℝ))) = -(1 / 2) := by field_simp
  rw [h4, ← sub_eq_add_neg] at h3
  rw [sub_eq_add_neg]
  linarith

/-- Pointwise Hardy bound along the ray from `c` through `y`. -/
lemma ybound {n : ℕ} (g : Space n → ℝ) (hg : ContDiff ℝ 1 g) (c y : Space n) {σ k α : ℝ}
    (hσ : 0 < σ) (hk0 : 0 ≤ k) (hk : k < σ) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    ENNReal.ofReal ((g y - g (c + α • (y - c))) ^ 2) ≤
      ENNReal.ofReal (2 / (σ * Real.sqrt (σ - k))) *
        ∫⁻ t in Ioc α 1, ENNReal.ofReal (((σ - t * k) * Real.sqrt (σ - t * k)) *
          ‖fderiv ℝ g (c + t • (y - c))‖ ^ 2 * ‖y - c‖ ^ 2) := by
  have hcont : Continuous (fderiv ℝ g) := hg.continuous_fderiv one_ne_zero
  refine (ftc_sq g hg c y hα1.le).trans ?_
  set F : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.sqrt (1 / ((σ - t * k) * Real.sqrt (σ - t * k))))
  set G : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (Real.sqrt ((σ - t * k) * Real.sqrt (σ - t * k)) *
      (‖fderiv ℝ g (c + t • (y - c))‖ * ‖y - c‖))
  have hw : ∀ t ∈ Ioc α 1, 0 < (σ - t * k) * Real.sqrt (σ - t * k) := by
    intro t ht
    have : t * k ≤ k := by nlinarith [ht.2]
    have hp : 0 < σ - t * k := by linarith
    exact mul_pos hp (Real.sqrt_pos.2 hp)
  have e1 : ∫⁻ t in Ioc α 1, ENNReal.ofReal (‖fderiv ℝ g (c + t • (y - c))‖ * ‖y - c‖) =
      ∫⁻ t in Ioc α 1, F t * G t := by
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only [F, G]
    rw [← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← mul_assoc, ← Real.sqrt_mul (by
      have := hw t ht; positivity), one_div_mul_cancel (hw t ht).ne', Real.sqrt_one, one_mul]
  have e2 : ∫⁻ t in Ioc α 1, F t ^ 2 =
      ∫⁻ t in Ioc α 1, ENNReal.ofReal (1 / ((σ - t * k) * Real.sqrt (σ - t * k))) := by
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only [F]
    rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (by have := hw t ht; positivity)]
  have e3 : ∫⁻ t in Ioc α 1, G t ^ 2 =
      ∫⁻ t in Ioc α 1, ENNReal.ofReal (((σ - t * k) * Real.sqrt (σ - t * k)) *
          ‖fderiv ℝ g (c + t • (y - c))‖ ^ 2 * ‖y - c‖ ^ 2) := by
    apply setLIntegral_congr_fun measurableSet_Ioc
    intro t ht
    simp only [G]
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow, mul_pow,
      Real.sq_sqrt (hw t ht).le]
    ring_nf
  have hFm : AEMeasurable F (volume.restrict (Ioc α 1)) := by
    apply Measurable.aemeasurable; simp only [F]; fun_prop
  have hGm : AEMeasurable G (volume.restrict (Ioc α 1)) := by
    apply Measurable.aemeasurable; simp only [G]
    apply Measurable.ennreal_ofReal
    apply Continuous.measurable; fun_prop
  rw [e1]
  refine (lint_cs _ hFm hGm).trans ?_
  rw [e2, e3]
  gcongr
  exact lint_hardy1 hσ hk0 hk hα0 hα1

lemma xbound {n : ℕ} {α σ q M L : ℝ} (hαh : 1 / 2 ≤ α) (hαn : 1 / 2 ≤ α ^ n) (hσ : 0 < σ)
    (_hq : 0 ≤ q) (hM : 0 ≤ M) (hL : 0 ≤ L) :
    ∫⁻ t in Ioc α 1, (if q < t * σ then ENNReal.ofReal ((t ^ n)⁻¹) *
        (ENNReal.ofReal (2 / (σ * Real.sqrt (σ - q / t))) *
          ENNReal.ofReal (((σ - q) * Real.sqrt (σ - q)) * M * (L / t) ^ 2)) else 0) ≤
      if q < σ then ENNReal.ofReal (32 / σ ^ 2 * (σ - q) ^ 2 * M * L ^ 2) else 0 := by
  by_cases hqσ : q < σ
  · rw [if_pos hqσ]
    set W := (σ - q) * Real.sqrt (σ - q)
    have hW : 0 ≤ W := mul_nonneg (by linarith) (Real.sqrt_nonneg _)
    set C := ENNReal.ofReal (16 / σ * W * M * L ^ 2)
    calc _ ≤ ∫⁻ t in Ioc α 1, (Ioc (q / σ) 1).indicator
            (fun t => C * ENNReal.ofReal (1 / Real.sqrt (t * σ - q))) t := by
          apply setLIntegral_mono' measurableSet_Ioc
          intro t ht
          split_ifs with h
          · have ht0 : 0 < t := by linarith [ht.1]
            have hmem : t ∈ Ioc (q / σ) 1 := ⟨by rw [div_lt_iff₀ hσ]; exact h, ht.2⟩
            rw [indicator_of_mem hmem]
            have hs : 0 < t * σ - q := by linarith
            have hsq : 0 < Real.sqrt (t * σ - q) := Real.sqrt_pos.2 hs
            have hsub : t * σ - q ≤ σ - q / t := by
              have e : σ - q / t = (t * σ - q) / t := by field_simp
              rw [e]; exact le_div_self hs.le ht0 ht.2
            have hsq2 : Real.sqrt (t * σ - q) ≤ Real.sqrt (σ - q / t) := Real.sqrt_le_sqrt hsub
            have htn : (t ^ n)⁻¹ ≤ 2 := by
              have : α ^ n ≤ t ^ n := pow_le_pow_left₀ (by linarith) ht.1.le n
              rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
            have hLt : (L / t) ^ 2 ≤ 4 * L ^ 2 := by
              have : L / t ≤ 2 * L := by
                rw [div_le_iff₀ ht0]; nlinarith [ht.1]
              nlinarith [div_nonneg hL ht0.le]
            have hb : 2 / (σ * Real.sqrt (σ - q / t)) ≤ 2 / (σ * Real.sqrt (t * σ - q)) := by
              gcongr
            rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
              ← ENNReal.ofReal_mul (by positivity)]
            apply ENNReal.ofReal_le_ofReal
            calc (t ^ n)⁻¹ * (2 / (σ * Real.sqrt (σ - q / t)) * (W * M * (L / t) ^ 2))
                ≤ 2 * (2 / (σ * Real.sqrt (t * σ - q)) * (W * M * (4 * L ^ 2))) := by
                  gcongr
              _ = 16 / σ * W * M * L ^ 2 * (1 / Real.sqrt (t * σ - q)) := by
                  field_simp; ring
          · exact zero_le
      _ ≤ ∫⁻ t, (Ioc (q / σ) 1).indicator
            (fun t => C * ENNReal.ofReal (1 / Real.sqrt (t * σ - q))) t :=
          setLIntegral_le_lintegral _ _
      _ = C * ENNReal.ofReal (2 / σ * Real.sqrt (σ - q)) := by
          rw [lintegral_indicator measurableSet_Ioc, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
            lint_sing hσ hqσ]
      _ = ENNReal.ofReal (32 / σ ^ 2 * (σ - q) ^ 2 * M * L ^ 2) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          have h2 : Real.sqrt (σ - q) ^ 2 = σ - q := Real.sq_sqrt (by linarith)
          calc 16 / σ * W * M * L ^ 2 * (2 / σ * Real.sqrt (σ - q))
              = 32 / σ ^ 2 * (σ - q) * Real.sqrt (σ - q) ^ 2 * M * L ^ 2 := by
                simp only [W]; field_simp; ring
            _ = 32 / σ ^ 2 * (σ - q) ^ 2 * M * L ^ 2 := by rw [h2]; ring
  · rw [if_neg hqσ]
    apply le_of_eq
    rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioc, lintegral_zero]
    intro t ht
    have : ¬ (q < t * σ) := by
      push Not
      nlinarith [ht.2]
    simp only [if_neg this]

lemma termA {n : ℕ} {K : Set (Space n)} (hopen : IsOpen K) (hconv : Convex ℝ K) {c : Space n}
    {r D : ℝ} (hr : 0 < r) (hball : Metric.ball c r ⊆ K) (hD : K ⊆ Metric.closedBall c D)
    {σ α : ℝ} (hσ : 0 < σ) (hαh : 1 / 2 ≤ α) (hα1 : α < 1) (hαn : 1 / 2 ≤ α ^ n)
    (g : Space n → ℝ) (hg : ContDiff ℝ 1 g) :
    ∫⁻ y in {y | gaugeAt K c y < σ}, ENNReal.ofReal ((g y - g (c + α • (y - c))) ^ 2) ≤
      ENNReal.ofReal (32 * D ^ 2) * ∫⁻ y in {y | gaugeAt K c y < σ},
        ENNReal.ofReal ((σ - gaugeAt K c y) ^ 2 * ‖fderiv ℝ g y‖ ^ 2) := by
  set p := gaugeAt K c with hp_def
  have hp : Continuous p := p_cont hconv hr hball
  have hN : Continuous (fun x => ‖fderiv ℝ g x‖) := (hg.continuous_fderiv one_ne_zero).norm
  set A := {y | p y < σ} with hA_def
  have hA : MeasurableSet A := measurableSet_lt hp.measurable measurable_const
  set F : Space n → ℝ → ℝ≥0∞ := fun y t => ENNReal.ofReal (2 / (σ * Real.sqrt (σ - p y))) *
    ENNReal.ofReal (((σ - t * p y) * Real.sqrt (σ - t * p y)) *
      ‖fderiv ℝ g (c + t • (y - c))‖ ^ 2 * ‖y - c‖ ^ 2) with hF
  set H : ℝ → Space n → ℝ≥0∞ := fun t x => ENNReal.ofReal (2 / (σ * Real.sqrt (σ - p x / t))) *
    ENNReal.ofReal (((σ - p x) * Real.sqrt (σ - p x)) * ‖fderiv ℝ g x‖ ^ 2 * (‖x - c‖ / t) ^ 2)
    with hH
  set J : ℝ → Space n → ℝ≥0∞ := fun t x =>
    if p x < t * σ then ENNReal.ofReal ((t ^ n)⁻¹) * H t x else 0 with hJ
  -- Step 1: pointwise Hardy bound
  have s1 : ∫⁻ y in A, ENNReal.ofReal ((g y - g (c + α • (y - c))) ^ 2) ≤
      ∫⁻ y in A, ∫⁻ t in Ioc α 1, F y t := by
    apply setLIntegral_mono' hA
    intro y hy
    refine (ybound g hg c y hσ (p_nonneg y) hy (by linarith) hα1).trans (le_of_eq ?_)
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  -- Step 2: swap
  have hFm : Measurable (Function.uncurry F) := by
    simp only [F, Function.uncurry_def]
    fun_prop
  have s2 : ∫⁻ y in A, ∫⁻ t in Ioc α 1, F y t = ∫⁻ t in Ioc α 1, ∫⁻ y in A, F y t :=
    lintegral_lintegral_swap hFm.aemeasurable
  -- Step 3: substitution x = c + t (y - c)
  have s3 : ∀ t ∈ Ioc α 1, ∫⁻ y in A, F y t = ∫⁻ x, J t x := by
    intro t ht
    have ht0 : 0 < t := by linarith [ht.1]
    rw [← lintegral_indicator hA]
    have e : ∀ y, A.indicator (fun y => F y t) y =
        (fun x => if p x < t * σ then H t x else 0) (c + t • (y - c)) := by
      intro y
      have hps : p (c + t • (y - c)) = t * p y := p_scale ht0.le y
      simp only
      rw [hps]
      by_cases hy : y ∈ A
      · rw [indicator_of_mem hy, if_pos ((mul_lt_mul_iff_right₀ ht0).2 hy)]
        simp only [F, H]
        rw [hps, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos ht0,
          mul_div_cancel_left₀ _ ht0.ne', mul_div_cancel_left₀ _ ht0.ne']
      · rw [indicator_of_notMem hy, if_neg (fun h => hy ((mul_lt_mul_iff_right₀ ht0).1 h))]
    rw [lintegral_congr e, lint_scale c ht0 (fun x => if p x < t * σ then H t x else 0),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_congr
    intro x
    simp only [J]
    split_ifs <;> simp
  have s3' : ∫⁻ t in Ioc α 1, ∫⁻ y in A, F y t = ∫⁻ t in Ioc α 1, ∫⁻ x, J t x :=
    setLIntegral_congr_fun measurableSet_Ioc s3
  -- Step 4: swap back
  have hJm : Measurable (Function.uncurry J) := by
    simp only [J, H, Function.uncurry_def]
    refine Measurable.ite ?_ ?_ measurable_const
    · exact measurableSet_lt (by fun_prop) (by fun_prop)
    · fun_prop
  have s4 : ∫⁻ t in Ioc α 1, ∫⁻ x, J t x = ∫⁻ x, ∫⁻ t in Ioc α 1, J t x :=
    lintegral_lintegral_swap hJm.aemeasurable
  -- Step 5: per-x bound
  have s5 : ∀ x, ∫⁻ t in Ioc α 1, J t x ≤
      A.indicator (fun x => ENNReal.ofReal (32 * D ^ 2) *
        ENNReal.ofReal ((σ - p x) ^ 2 * ‖fderiv ℝ g x‖ ^ 2)) x := by
    intro x
    have hx := xbound (n := n) (q := p x) (M := ‖fderiv ℝ g x‖ ^ 2) (L := ‖x - c‖) hαh hαn hσ
      (p_nonneg x) (by positivity) (norm_nonneg _)
    refine hx.trans ?_
    split_ifs with h
    · rw [indicator_of_mem (show x ∈ A from h), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      have hL := p_norm hopen hconv hr hball hD hσ h
      have hL2 : ‖x - c‖ ^ 2 ≤ σ ^ 2 * D ^ 2 := by
        rw [← mul_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hL 2
      have : 32 / σ ^ 2 * ‖x - c‖ ^ 2 ≤ 32 * D ^ 2 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
      calc 32 / σ ^ 2 * (σ - p x) ^ 2 * ‖fderiv ℝ g x‖ ^ 2 * ‖x - c‖ ^ 2
          = (32 / σ ^ 2 * ‖x - c‖ ^ 2) * ((σ - p x) ^ 2 * ‖fderiv ℝ g x‖ ^ 2) := by ring
        _ ≤ (32 * D ^ 2) * ((σ - p x) ^ 2 * ‖fderiv ℝ g x‖ ^ 2) := by gcongr
    · exact zero_le
  calc _ ≤ ∫⁻ y in A, ∫⁻ t in Ioc α 1, F y t := s1
    _ = ∫⁻ x, ∫⁻ t in Ioc α 1, J t x := by rw [s2, s3', s4]
    _ ≤ ∫⁻ x, A.indicator (fun x => ENNReal.ofReal (32 * D ^ 2) *
        ENNReal.ofReal ((σ - p x) ^ 2 * ‖fderiv ℝ g x‖ ^ 2)) x := lintegral_mono s5
    _ = _ := by
        rw [lintegral_indicator hA, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]

lemma set_scale {n : ℕ} {K : Set (Space n)} {c : Space n} (hp : Continuous (gaugeAt K c))
    {t : ℝ} (ht : 0 < t) (a : ℝ)
    (φ : Space n → ℝ≥0∞) :
    ∫⁻ y in {y | gaugeAt K c y < t * a}, φ y =
      ENNReal.ofReal (t ^ n) * ∫⁻ x in {x | gaugeAt K c x < a}, φ (c + t • (x - c)) := by
  have hm : ∀ b : ℝ, MeasurableSet {y : Space n | gaugeAt K c y < b} := by
    intro b
    exact measurableSet_lt hp.measurable measurable_const
  rw [← lintegral_indicator (hm _), ← lintegral_indicator (hm _)]
  have e : ∀ x, {x | gaugeAt K c x < a}.indicator (fun x => φ (c + t • (x - c))) x =
      {y | gaugeAt K c y < t * a}.indicator φ (c + t • (x - c)) := by
    intro x
    by_cases hx : gaugeAt K c x < a
    · rw [indicator_of_mem (show x ∈ {x | gaugeAt K c x < a} from hx), indicator_of_mem]
      show gaugeAt K c (c + t • (x - c)) < t * a
      rw [p_scale ht.le]; exact (mul_lt_mul_iff_right₀ ht).2 hx
    · rw [indicator_of_notMem (show x ∉ {x | gaugeAt K c x < a} from hx), indicator_of_notMem]
      show ¬ gaugeAt K c (c + t • (x - c)) < t * a
      rw [p_scale ht.le]; exact fun h => hx ((mul_lt_mul_iff_right₀ ht).1 h)
  rw [lintegral_congr e, lint_scale c ht, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
    mul_inv_cancel₀ (pow_pos ht n).ne', ENNReal.ofReal_one, one_mul]


lemma termB {n : ℕ} (hn : 1 ≤ n) {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (hconv : Convex ℝ K) {c : Space n} {r P : ℝ} (hr : 0 < r)
    (hball : Metric.ball c r ⊆ K) (hP0 : 0 ≤ P) (hP : poincare K ≤ ENNReal.ofReal P)
    {σ α : ℝ} (hσ : 0 < σ) (hαh : 1 / 2 ≤ α) (hα : α = 1 - 1 / (2 * (n : ℝ)))
    (hαn : 1 / 2 ≤ α ^ n) (g : Space n → ℝ) (hg : ContDiff ℝ 1 g) :
    ∫⁻ y in {y | gaugeAt K c y < σ}, ENNReal.ofReal ((g (c + α • (y - c)) -
        (volume K).toReal⁻¹ * ∫ x in K, g (c + (α * σ) • (x - c))) ^ 2) ≤
      ENNReal.ofReal (8 * (n : ℝ) ^ 2 * P) * ∫⁻ y in {y | gaugeAt K c y < σ},
        ENNReal.ofReal ((σ - gaugeAt K c y) ^ 2 * ‖fderiv ℝ g y‖ ^ 2) := by
  set p := gaugeAt K c with hp_def
  have hp : Continuous p := p_cont hconv hr hball
  have hα0 : 0 < α := by linarith
  have hα1 : α ≤ 1 := by
    rw [hα]; have : 0 ≤ 1 / (2 * (n : ℝ)) := by positivity
    linarith
  have hsσ : α * σ ≤ σ := mul_le_of_le_one_left hσ.le hα1
  set s := α * σ with hs
  have hs0 : 0 < s := mul_pos hα0 hσ
  set G : Space n → ℝ := fun x => g (c + s • (x - c)) with hG
  set z := (volume K).toReal⁻¹ * ∫ x in K, G x with hz
  have hK : {x | p x < 1} = K := by
    ext x; exact p_lt_one_iff hopen hconv hr hball x
  have hdiff : Differentiable ℝ g := hg.differentiable one_ne_zero
  have hGc : ContDiff ℝ 1 G := hg.comp (by fun_prop)
  -- derivative of G
  have hGd : ∀ x, ‖fderiv ℝ G x‖ ^ 2 = s ^ 2 * ‖fderiv ℝ g (c + s • (x - c))‖ ^ 2 := by
    intro x
    have hl : HasFDerivAt (fun x : Space n => c + s • (x - c))
        (s • ContinuousLinearMap.id ℝ (Space n)) x := by
      have := ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const c).const_smul s
      simpa using this.const_add c
    have h := ((hdiff (c + s • (x - c))).hasFDerivAt.comp x hl).fderiv
    rw [show fderiv ℝ G x = _ from h, ContinuousLinearMap.comp_smul,
      ContinuousLinearMap.comp_id, norm_smul, Real.norm_eq_abs, abs_of_pos hs0, mul_pow]
  -- Step b1: rescale by σ
  have b1 : ∫⁻ y in {y | p y < σ}, ENNReal.ofReal ((g (c + α • (y - c)) - z) ^ 2) =
      ENNReal.ofReal (σ ^ n) * ∫⁻ x in K, ENNReal.ofReal ((G x - z) ^ 2) := by
    have := set_scale (K := K) (c := c) hp hσ 1
      (fun y => ENNReal.ofReal ((g (c + α • (y - c)) - z) ^ 2))
    rw [mul_one, hK] at this
    rw [this]
    congr 2; funext x
    simp only [G, add_sub_cancel_left, smul_smul, hs]
  -- Step b2: Poincaré
  have b2 := poinc_C1 hopen hbdd hP G hGc
  -- Step b3: rescale back by s
  have b3 : ENNReal.ofReal (s ^ n) * ∫⁻ x in K, ENNReal.ofReal (‖fderiv ℝ G x‖ ^ 2) =
      ∫⁻ y in {y | p y < s}, ENNReal.ofReal (s ^ 2 * ‖fderiv ℝ g y‖ ^ 2) := by
    have := set_scale (K := K) (c := c) hp hs0 1
      (fun y => ENNReal.ofReal (s ^ 2 * ‖fderiv ℝ g y‖ ^ 2))
    rw [mul_one, hK] at this
    rw [this]
    congr 2; funext x
    rw [hGd]
  -- Step b4: compare weights on {p < s} ⊆ {p < σ}
  have hsub : {y | p y < s} ⊆ {y | p y < σ} := by
    intro y hy; simp only [mem_ofPred_eq] at hy ⊢
    have : s ≤ σ := hsσ
    linarith
  have b4 : ∫⁻ y in {y | p y < s}, ENNReal.ofReal (s ^ 2 * ‖fderiv ℝ g y‖ ^ 2) ≤
      ENNReal.ofReal (4 * (n : ℝ) ^ 2) * ∫⁻ y in {y | p y < σ},
        ENNReal.ofReal ((σ - p y) ^ 2 * ‖fderiv ℝ g y‖ ^ 2) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans ?_ (lintegral_mono_set hsub)
    apply setLIntegral_mono' (measurableSet_lt hp.measurable measurable_const)
    intro y hy
    simp only [mem_ofPred_eq] at hy
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h1 : σ ≤ 2 * n * (σ - p y) := by
      have : σ - s = σ / (2 * n) := by rw [hs, hα]; field_simp; ring
      have h2 : σ / (2 * n) < σ - p y := by linarith
      rw [div_lt_iff₀ (by positivity)] at h2; linarith
    have h3 : s ^ 2 ≤ 4 * n ^ 2 * (σ - p y) ^ 2 := by
      have : s ≤ σ := hsσ
      nlinarith [p_nonneg (K := K) (c := c) y]
    calc s ^ 2 * ‖fderiv ℝ g y‖ ^ 2 ≤ (4 * n ^ 2 * (σ - p y) ^ 2) * ‖fderiv ℝ g y‖ ^ 2 := by
          gcongr
      _ = 4 * (n : ℝ) ^ 2 * ((σ - p y) ^ 2 * ‖fderiv ℝ g y‖ ^ 2) := by ring
  -- assemble
  have hσn : ENNReal.ofReal (σ ^ n) = ENNReal.ofReal ((α ^ n)⁻¹) * ENNReal.ofReal (s ^ n) := by
    rw [← ENNReal.ofReal_mul (by positivity), hs, mul_pow, ← mul_assoc,
      inv_mul_cancel₀ (pow_pos hα0 n).ne', one_mul]
  have hαinv : (α ^ n)⁻¹ ≤ 2 := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]; linarith
  rw [b1]
  calc ENNReal.ofReal (σ ^ n) * ∫⁻ x in K, ENNReal.ofReal ((G x - z) ^ 2)
      ≤ ENNReal.ofReal (σ ^ n) * (ENNReal.ofReal P *
          ∫⁻ x in K, ENNReal.ofReal (‖fderiv ℝ G x‖ ^ 2)) := by gcongr
    _ = ENNReal.ofReal P * ENNReal.ofReal ((α ^ n)⁻¹) *
          (ENNReal.ofReal (s ^ n) * ∫⁻ x in K, ENNReal.ofReal (‖fderiv ℝ G x‖ ^ 2)) := by
          rw [hσn]; ring
    _ ≤ ENNReal.ofReal P * ENNReal.ofReal 2 * (ENNReal.ofReal (4 * (n : ℝ) ^ 2) *
          ∫⁻ y in {y | p y < σ}, ENNReal.ofReal ((σ - p y) ^ 2 * ‖fderiv ℝ g y‖ ^ 2)) := by
          rw [b3]
          gcongr
    _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hP0, ← ENNReal.ofReal_mul (by positivity)]
          congr 2; ring

end KVAux_smooth_ipi

open KVAux_smooth_ipi

theorem solution {n : ℕ} (hn : 1 ≤ n) {K : Set (Space n)} (hopen : IsOpen K)
    (hbdd : Bornology.IsBounded K) (hconv : Convex ℝ K) {c : Space n} {r D P : ℝ}
    (hr : 0 < r) (hball : Metric.ball c r ⊆ K) (hD : K ⊆ Metric.closedBall c D)
    (hP0 : 0 ≤ P) (hP : poincare K ≤ ENNReal.ofReal P)
    {σ : ℝ} (hσ0 : 0 < σ) (hσ1 : σ ≤ 1) (g : Space n → ℝ) (hg : ContDiff ℝ 1 g) :
    ∃ z : ℝ, ∫ y in {y | gaugeAt K c y < σ}, (g y - z) ^ 2 ≤
      (128 * D ^ 2 + 32 * (n : ℝ) ^ 2 * P) *
        ∫ y in {y | gaugeAt K c y < σ}, (σ - gaugeAt K c y) ^ 2 * ‖fderiv ℝ g y‖ ^ 2 := by
  obtain ⟨_, hαh, hα1, hαn⟩ := alpha_facts hn
  set α := 1 - 1 / (2 * (n : ℝ)) with hα
  have hp : Continuous (gaugeAt K c) := p_cont hconv hr hball
  have hgc : Continuous g := hg.continuous
  have hN : Continuous (fun x => ‖fderiv ℝ g x‖) := (hg.continuous_fderiv one_ne_zero).norm
  refine ⟨(volume K).toReal⁻¹ * ∫ x in K, g (c + (α * σ) • (x - c)), ?_⟩
  set z := (volume K).toReal⁻¹ * ∫ x in K, g (c + (α * σ) • (x - c)) with hz
  set A := {y | gaugeAt K c y < σ} with hA_def
  have hA : MeasurableSet A := measurableSet_lt hp.measurable measurable_const
  set I := ∫⁻ y in A, ENNReal.ofReal ((σ - gaugeAt K c y) ^ 2 * ‖fderiv ℝ g y‖ ^ 2) with hI
  have tA := termA hopen hconv hr hball hD hσ0 hαh hα1 hαn g hg
  have tB := termB hn hopen hbdd hconv hr hball hP0 hP hσ0 hαh hα hαn g hg
  have hL : ∫⁻ y in A, ENNReal.ofReal ((g y - z) ^ 2) ≤
      ENNReal.ofReal (128 * D ^ 2 + 32 * (n : ℝ) ^ 2 * P) * I := by
    have hpt : ∀ y, ENNReal.ofReal ((g y - z) ^ 2) ≤
        2 * ENNReal.ofReal ((g y - g (c + α • (y - c))) ^ 2) +
          2 * ENNReal.ofReal ((g (c + α • (y - c)) - z) ^ 2) := by
      intro y
      calc ENNReal.ofReal ((g y - z) ^ 2)
          ≤ ENNReal.ofReal (2 * (g y - g (c + α • (y - c))) ^ 2 +
              2 * (g (c + α • (y - c)) - z) ^ 2) := by
            apply ENNReal.ofReal_le_ofReal
            nlinarith [sq_nonneg (g y - 2 * g (c + α • (y - c)) + z)]
        _ = _ := by
            rw [ENNReal.ofReal_add (by positivity) (by positivity),
              ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num),
              ENNReal.ofReal_ofNat]
    have h64 : ENNReal.ofReal (2 * (32 * D ^ 2)) = 2 * ENNReal.ofReal (32 * D ^ 2) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    have h16 : ENNReal.ofReal (2 * (8 * (n : ℝ) ^ 2 * P)) =
        2 * ENNReal.ofReal (8 * (n : ℝ) ^ 2 * P) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    have hm1 : Measurable (fun y => 2 * ENNReal.ofReal ((g y - g (c + α • (y - c))) ^ 2)) := by
      fun_prop
    calc ∫⁻ y in A, ENNReal.ofReal ((g y - z) ^ 2)
        ≤ ∫⁻ y in A, (2 * ENNReal.ofReal ((g y - g (c + α • (y - c))) ^ 2) +
          2 * ENNReal.ofReal ((g (c + α • (y - c)) - z) ^ 2)) := lintegral_mono hpt
      _ = 2 * (∫⁻ y in A, ENNReal.ofReal ((g y - g (c + α • (y - c))) ^ 2)) +
          2 * ∫⁻ y in A, ENNReal.ofReal ((g (c + α • (y - c)) - z) ^ 2) := by
          rw [lintegral_add_left hm1, lintegral_const_mul' _ _ (by simp),
            lintegral_const_mul' _ _ (by simp)]
      _ ≤ 2 * (ENNReal.ofReal (32 * D ^ 2) * I) +
          2 * (ENNReal.ofReal (8 * (n : ℝ) ^ 2 * P) * I) := by
          gcongr
      _ = ENNReal.ofReal (64 * D ^ 2 + 16 * (n : ℝ) ^ 2 * P) * I := by
          rw [← mul_assoc, ← mul_assoc, ← add_mul,
            show (64 : ℝ) * D ^ 2 + 16 * (n : ℝ) ^ 2 * P =
              2 * (32 * D ^ 2) + 2 * (8 * (n : ℝ) ^ 2 * P) by ring,
            ENNReal.ofReal_add (by positivity) (by positivity), h64, h16]
      _ ≤ ENNReal.ofReal (128 * D ^ 2 + 32 * (n : ℝ) ^ 2 * P) * I := by
          exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
            (by nlinarith [sq_nonneg D, mul_nonneg (sq_nonneg (n : ℝ)) hP0])) I
  have hsubA : A ⊆ Metric.closedBall c (σ * D) := by
    intro y hy
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact p_norm hopen hconv hr hball hD hσ0 hy
  have hwc : Continuous (fun y => (σ - gaugeAt K c y) ^ 2 * ‖fderiv ℝ g y‖ ^ 2) := by fun_prop
  have hwi : IntegrableOn (fun y => (σ - gaugeAt K c y) ^ 2 * ‖fderiv ℝ g y‖ ^ 2) A :=
    (hwc.continuousOn.integrableOn_compact (isCompact_closedBall c (σ * D))).mono_set hsubA
  have hIfin : I < ⊤ := hwi.lintegral_lt_top
  have e1 : ∫ y in A, (g y - z) ^ 2 = (∫⁻ y in A, ENNReal.ofReal ((g y - z) ^ 2)).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun y => by positivity))
      (by fun_prop : Continuous (fun y => (g y - z) ^ 2)).aestronglyMeasurable
  have e2 : ∫ y in A, (σ - gaugeAt K c y) ^ 2 * ‖fderiv ℝ g y‖ ^ 2 = I.toReal :=
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall (fun y => by positivity))
      hwc.aestronglyMeasurable
  rw [e1, e2]
  have hC : 0 ≤ 128 * D ^ 2 + 32 * (n : ℝ) ^ 2 * P := by positivity
  calc (∫⁻ y in A, ENNReal.ofReal ((g y - z) ^ 2)).toReal
      ≤ (ENNReal.ofReal (128 * D ^ 2 + 32 * (n : ℝ) ^ 2 * P) * I).toReal :=
        ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hIfin.ne) hL
    _ = (128 * D ^ 2 + 32 * (n : ℝ) ^ 2 * P) * I.toReal := by
        rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC]
