-- Prove2me | solution 1 for SmithRenewal.Elementary.Supplement.semi_markov_limit
-- status  : ACCEPTED   (prove)
-- author  : @mikedeng1
-- created : 2026-11-27T07:26:13.679022+00:00
-- url     : https://prove2.me/submissions/adad5c63-94d2-4cc4-8393-161c2c5eb406

import Mathlib
import Definitions.hex_44.hex_10.Def_SmithRenewal_Elementary_Supplement_SemiMarkov

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

open SmithRenewal
open SmithRenewal.Elementary
open SmithRenewal.Elementary.Supplement

/-- Smith, Renewal Theory and Its Ramifications, J. R. Statist. Soc. B 20(2):243–283
(1958), DOI 10.1111/j.2517-6161.1958.tb00294.x, §2.2, p. 261 (PDF 19),
Theorem (unnumbered). Companion theorem; not used in the proof of the published goal.

**Formalization Note** A countable discrete state space and arbitrary initial entry law
are retained. The nonperiodicity premise applies to the elapsed return-time law only for
persistent targets. The three clauses include the recurrent ratio, infinite-mean zero,
and transient zero cases. The model uses half-open sojourn intervals and the minimal
cemetery continuation at an accumulation of transition epochs. All means and probabilities
are extended nonnegative reals; no finite-mean condition is imposed at other states. -/
theorem solution {S : Type*} [Countable S] [MeasurableSpace S]
    [MeasurableSingletonClass S] (M : SemiMarkov S) (α : PMF S) (μ : S)
    (h_nonperiodic : Persistent M μ → Nonperiodic M μ)
    (h_mean : meanWait M μ < ∞) :
    (Persistent M μ →
      Tendsto (occupation M α μ) atTop
        (𝓝 (entryProbability M α μ * meanWait M μ / meanReturn M μ))) ∧
    (meanReturn M μ = ∞ → Tendsto (occupation M α μ) atTop (𝓝 0)) ∧
    (¬ Persistent M μ → Tendsto (occupation M α μ) atTop (𝓝 0)) := by
      have hKRT : ∀ (F : Measure ℝ) [IsProbabilityMeasure F] (hF0 : F (Set.Iio 0) = 0)
          (hnl : ∀ d : ℝ, 0 < d → ¬ ∀ᵐ r ∂F, ∃ k : ℕ, r = k * d)
          (z p : ℝ → ℝ≥0∞) (hzm : Measurable z) (hpm : Measurable p)
          (hza : AntitoneOn z (Set.Ici 0)) (hz0 : ∀ t, t < 0 → z t = 0) (hp0 : ∀ t, t < 0 → p t = 0)
          (hp1 : ∀ t, p t ≤ 1) (heq : ∀ t, p t = z t + ∫⁻ r, p (t - r) ∂F)
          (hzint : ∫⁻ t in Set.Ioi 0, z t < ∞),
          Tendsto p atTop (𝓝 ((∫⁻ t in Set.Ioi 0, z t) / ∫⁻ r, ENNReal.ofReal r ∂F)) := by
        clear h_mean h_nonperiodic M α μ
        have K1 : ∀ (F : Measure ℝ) [IsProbabilityMeasure F] (hF0 : F (Set.Iio 0) = 0)
          (hnl : ∀ d : ℝ, 0 < d → ¬ ∀ᵐ r ∂F, ∃ k : ℕ, r = k * d)
          (f : ℝ → ℝ) (B L δ : ℝ) (hδ : 0 < δ) (hf0 : ∀ t, 0 ≤ f t) (hfB : ∀ t, f t ≤ B)
          (hL : ∀ s t, |f s - f t| ≤ L * |s - t|) (hfneg : ∀ t, t < -δ → f t = 0)
          (heq : ∀ t, δ ≤ t → f t = ∫ r, f (t - r) ∂F),
          ∀ a : ℝ, Tendsto (fun t => f (t + a) - f t) atTop (𝓝 0) := by
          intro F _ hF0 hnl f B L δ hδ hf0 hfB hL hfneg heq
          have hL0 : 0 ≤ L := by
            have h := hL 1 0
            have h1 := abs_nonneg (f 1 - f 0)
            norm_num at h
            linarith
          have hcont : Continuous f := by
            have : LipschitzWith (Real.toNNReal L) f := by
              refine LipschitzWith.of_dist_le_mul fun s t => ?_
              rw [Real.dist_eq, Real.dist_eq, Real.coe_toNNReal L hL0]
              exact hL s t
            exact this.continuous
          have hfm : Measurable f := hcont.measurable
          have hFnn : ∀ᵐ r ∂F, 0 ≤ r := by
            rw [ae_iff]
            simpa [Set.Iio, not_le] using hF0
          let g : ℝ → ℝ≥0∞ := fun t => ENNReal.ofReal (f t ^ 2)
          let v : ℝ → ℝ≥0∞ := fun t => ∫⁻ r, ENNReal.ofReal ((f (t - r) - f t) ^ 2) ∂F
          have hgm : Measurable g := (hfm.pow_const 2).ennreal_ofReal
          have hvm2 : Measurable (fun q : ℝ × ℝ => ENNReal.ofReal ((f (q.1 - q.2) - f q.1) ^ 2)) :=
            (((hfm.comp (measurable_fst.sub measurable_snd)).sub
              (hfm.comp measurable_fst)).pow_const 2).ennreal_ofReal
          have hvm : Measurable v := hvm2.lintegral_prod_right'
          have hgB : ∀ t, g t ≤ ENNReal.ofReal (B ^ 2) := fun t =>
            ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hf0 t) (hfB t) 2)
          -- variance identity
          have hvar : ∀ t, δ ≤ t → v t + g t = ∫⁻ r, g (t - r) ∂F := by
            intro t ht
            have hi1 : Integrable (fun r => f (t - r)) F := by
              refine Integrable.of_bound (hfm.comp (measurable_const.sub measurable_id)).aestronglyMeasurable B ?_
              exact Eventually.of_forall fun r => by
                rw [Real.norm_eq_abs, abs_of_nonneg (hf0 _)]; exact hfB _
            have hi2 : Integrable (fun r => f (t - r) ^ 2) F := by
              refine Integrable.of_bound ((hfm.comp (measurable_const.sub measurable_id)).pow_const 2).aestronglyMeasurable (B ^ 2) ?_
              exact Eventually.of_forall fun r => by
                rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
                exact pow_le_pow_left₀ (hf0 _) (hfB _) 2
            have hi3 : Integrable (fun r => (f (t - r) - f t) ^ 2) F := by
              have : (fun r => (f (t - r) - f t) ^ 2) =
                  fun r => (f (t - r) ^ 2 - 2 * f t * f (t - r)) + f t ^ 2 := by
                funext r; ring
              rw [this]
              exact (hi2.sub (hi1.const_mul _)).add (integrable_const _)
            have hval : ∫ r, (f (t - r) - f t) ^ 2 ∂F = ∫ r, f (t - r) ^ 2 ∂F - f t ^ 2 := by
              have : (fun r => (f (t - r) - f t) ^ 2) =
                  fun r => (f (t - r) ^ 2 - 2 * f t * f (t - r)) + f t ^ 2 := by
                funext r; ring
              have hs1 : Integrable (fun r => f (t - r) ^ 2 - 2 * f t * f (t - r)) F := hi2.sub (hi1.const_mul _)
              rw [this, integral_add hs1 (integrable_const _),
                integral_sub hi2 (hi1.const_mul _), integral_const_mul, ← heq t ht]
              simp
              ring
            have e1 : v t = ENNReal.ofReal (∫ r, (f (t - r) - f t) ^ 2 ∂F) :=
              (ofReal_integral_eq_lintegral_ofReal hi3 (Eventually.of_forall fun r => sq_nonneg _)).symm
            have e2 : ∫⁻ r, g (t - r) ∂F = ENNReal.ofReal (∫ r, f (t - r) ^ 2 ∂F) :=
              (ofReal_integral_eq_lintegral_ofReal hi2 (Eventually.of_forall fun r => sq_nonneg _)).symm
            rw [e1, e2]
            show _ + ENNReal.ofReal (f t ^ 2) = _
            rw [← ENNReal.ofReal_add (integral_nonneg fun r => sq_nonneg _) (sq_nonneg _), hval]
            congr 1; ring
          -- energy estimate
          have hIfin : ∀ N, ∫⁻ t in Set.Iic N, g t ≠ ∞ := by
            intro N
            have h1 : ∫⁻ t in Set.Iic N, g t ≤
                ∫⁻ t, (Set.Icc (-δ) N).indicator (fun _ => ENNReal.ofReal (B ^ 2)) t := by
              rw [← lintegral_indicator measurableSet_Iic]
              refine lintegral_mono fun t => ?_
              by_cases h1 : t ∈ Set.Iic N
              · by_cases h2 : t < -δ
                · rw [Set.indicator_of_mem h1]
                  simp [g, hfneg t h2]
                · have h3 : t ∈ Set.Icc (-δ) N := ⟨not_lt.1 h2, h1⟩
                  rw [Set.indicator_of_mem h1, Set.indicator_of_mem h3]
                  exact hgB t
              · rw [Set.indicator_of_notMem h1]; exact bot_le
            refine ne_top_of_le_ne_top ?_ h1
            rw [lintegral_indicator_const measurableSet_Icc, Real.volume_Icc]
            exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
          have hen : ∀ N, δ ≤ N → ∫⁻ t in Set.Ioc δ N, v t ≤ ∫⁻ t in Set.Iic δ, g t := by
            intro N hN
            have h1 : (∫⁻ t in Set.Ioc δ N, v t) + ∫⁻ t in Set.Ioc δ N, g t
                = ∫⁻ t in Set.Ioc δ N, ∫⁻ r, g (t - r) ∂F := by
              rw [← lintegral_add_left hvm]
              exact setLIntegral_congr_fun measurableSet_Ioc fun t ht => hvar t ht.1.le
            have h2 : ∫⁻ t in Set.Ioc δ N, ∫⁻ r, g (t - r) ∂F
                = ∫⁻ r, (∫⁻ t in Set.Ioc δ N, g (t - r)) ∂F :=
              lintegral_lintegral_swap (hgm.comp (measurable_fst.sub measurable_snd)).aemeasurable
            have h3 : ∫⁻ r, (∫⁻ t in Set.Ioc δ N, g (t - r)) ∂F ≤ ∫⁻ r, (∫⁻ t in Set.Iic N, g t) ∂F := by
              refine lintegral_mono_ae ?_
              filter_upwards [hFnn] with r hr
              calc ∫⁻ t in Set.Ioc δ N, g (t - r)
                  = ∫⁻ t, (Set.Ioc δ N).indicator (fun t => g (t - r)) t :=
                    (lintegral_indicator measurableSet_Ioc _).symm
                _ ≤ ∫⁻ t, (Set.Iic N).indicator g (t - r) := by
                    refine lintegral_mono fun t => ?_
                    by_cases ht : t ∈ Set.Ioc δ N
                    · have : t - r ∈ Set.Iic N := by
                        simp only [Set.mem_Iic]; linarith [ht.2]
                      rw [Set.indicator_of_mem ht, Set.indicator_of_mem this]
                    · rw [Set.indicator_of_notMem ht]; exact bot_le
                _ = ∫⁻ t, (Set.Iic N).indicator g t :=
                    lintegral_sub_right_eq_self (fun t => (Set.Iic N).indicator g t) r
                _ = ∫⁻ t in Set.Iic N, g t := lintegral_indicator measurableSet_Iic _
            have h4 : ∫⁻ t in Set.Iic N, g t = (∫⁻ t in Set.Iic δ, g t) + ∫⁻ t in Set.Ioc δ N, g t := by
              rw [← Set.Iic_union_Ioc_eq_Iic hN]
              exact lintegral_union measurableSet_Ioc (Set.Iic_disjoint_Ioc le_rfl)
            have h5 : ∫⁻ t in Set.Ioc δ N, g t ≠ ∞ :=
              ne_top_of_le_ne_top (hIfin N) (lintegral_mono_set Set.Ioc_subset_Iic_self)
            rw [lintegral_const, measure_univ, mul_one, h4] at h3
            rw [← h2, ← h1] at h3
            exact (ENNReal.add_le_add_iff_right h5).1 h3
          -- convergence along the support
          have hsupp : ∀ r0 ∈ F.support, Tendsto (fun t => f (t - r0) - f t) atTop (𝓝 0) := by
            intro r0 hr0
            rw [Metric.tendsto_atTop]
            intro ε hε
            set ρ : ℝ := ε / (6 * (L + 1)) with hρ
            have hρ0 : 0 < ρ := by positivity
            have hLρ : 3 * (L * ρ) ≤ ε / 2 := by
              have : (L + 1) * ρ = ε / 6 := by rw [hρ]; field_simp
              nlinarith only [this, hρ0, hL0]
            have hFb : 0 < F (Metric.ball r0 ρ) :=
              (Measure.mem_support_iff_forall r0).1 hr0 _ (Metric.ball_mem_nhds r0 hρ0)
            set c : ℝ≥0∞ := ENNReal.ofReal ((ε / 2) ^ 2) * F (Metric.ball r0 ρ) with hc
            have hc0 : c * ENNReal.ofReal ρ ≠ 0 := by
              refine mul_ne_zero (mul_ne_zero ?_ hFb.ne') ?_
              · have : (0:ℝ) < (ε / 2) ^ 2 := by positivity
                exact (ENNReal.ofReal_pos.2 this).ne'
              · simpa using hρ0
            let J : ℝ → ℝ≥0∞ := fun N => ∫⁻ t in Set.Ioc δ N, v t
            have hJ : ∀ N, J N ≤ ∫⁻ t in Set.Iic δ, g t := by
              intro N
              by_cases hN : δ ≤ N
              · exact hen N hN
              · simp [J, Set.Ioc_eq_empty (fun h => hN h.le)]
            have hs : (⨆ N, J N) ≠ ∞ := ne_top_of_le_ne_top (hIfin δ) (iSup_le hJ)
            have hN0 : ∃ N0, (⨆ N, J N) < J N0 + c * ENNReal.ofReal ρ := by
              by_contra hcon
              push Not at hcon
              have : (⨆ N, J N) + c * ENNReal.ofReal ρ ≤ ⨆ N, J N := by
                rw [ENNReal.iSup_add]; exact iSup_le hcon
              exact absurd this (not_le.2 (ENNReal.lt_add_right hs hc0))
            obtain ⟨N0, hN0⟩ := hN0
            refine ⟨max N0 δ, fun t ht => ?_⟩
            rw [Real.dist_eq, sub_zero]
            by_contra hcon
            push Not at hcon
            have hvlow : ∀ s ∈ Set.Ioc t (t + ρ), c ≤ v s := by
              intro s hs
              have hb : ∀ r ∈ Metric.ball r0 ρ, ENNReal.ofReal ((ε / 2) ^ 2) ≤
                  ENNReal.ofReal ((f (s - r) - f s) ^ 2) := by
                intro r hr
                refine ENNReal.ofReal_le_ofReal ?_
                rw [← sq_abs (f (s - r) - f s)]
                refine pow_le_pow_left₀ (by positivity) ?_ 2
                rw [Metric.mem_ball, Real.dist_eq] at hr
                have hst : |s - t| ≤ ρ := by
                  rw [abs_of_nonneg (by linarith [hs.1])]; linarith [hs.2]
                have a1 : |f (s - r) - f (t - r0)| ≤ L * (2 * ρ) := by
                  refine (hL _ _).trans (mul_le_mul_of_nonneg_left ?_ hL0)
                  have : s - r - (t - r0) = (s - t) - (r - r0) := by ring
                  rw [this]
                  exact (abs_sub _ _).trans (by linarith)
                have a2 : |f s - f t| ≤ L * ρ :=
                  (hL _ _).trans (mul_le_mul_of_nonneg_left hst hL0)
                have a3 : |f (t - r0) - f t| ≤ |f (s - r) - f s| + (|f (s - r) - f (t - r0)| + |f s - f t|) := by
                  have : f (t - r0) - f t = (f (s - r) - f s) - ((f (s - r) - f (t - r0)) - (f s - f t)) := by ring
                  rw [this]
                  exact (abs_sub _ _).trans (add_le_add_right (abs_sub _ _) _)
                linarith
              calc c = ∫⁻ r in Metric.ball r0 ρ, ENNReal.ofReal ((ε / 2) ^ 2) ∂F := by
                    rw [setLIntegral_const]
                _ ≤ ∫⁻ r in Metric.ball r0 ρ, ENNReal.ofReal ((f (s - r) - f s) ^ 2) ∂F :=
                    setLIntegral_mono' measurableSet_ball hb
                _ ≤ v s := setLIntegral_le_lintegral _ _
            have hδt : δ ≤ t := (le_max_right _ _).trans ht
            have hNt : N0 ≤ t := (le_max_left _ _).trans ht
            have h1 : J t + c * ENNReal.ofReal ρ ≤ J (t + ρ) := by
              have hu : Set.Ioc δ (t + ρ) = Set.Ioc δ t ∪ Set.Ioc t (t + ρ) :=
                (Set.Ioc_union_Ioc_eq_Ioc hδt (by linarith)).symm
              show _ ≤ ∫⁻ s in Set.Ioc δ (t + ρ), v s
              rw [hu, lintegral_union measurableSet_Ioc (Set.Ioc_disjoint_Ioc_of_le le_rfl)]
              refine add_le_add le_rfl ?_
              calc c * ENNReal.ofReal ρ = ∫⁻ s in Set.Ioc t (t + ρ), c := by
                    rw [setLIntegral_const, Real.volume_Ioc]; congr 2; ring
                _ ≤ _ := setLIntegral_mono' measurableSet_Ioc hvlow
            have h2 : J N0 ≤ J t := lintegral_mono_set (Set.Ioc_subset_Ioc_right hNt)
            have h3 : J (t + ρ) ≤ ⨆ N, J N := le_iSup J (t + ρ)
            exact absurd (hN0.trans_le ((add_le_add h2 le_rfl).trans (h1.trans h3))) (lt_irrefl _)
          -- the subgroup of asymptotic periods
          let H : AddSubgroup ℝ :=
            { carrier := {a | Tendsto (fun t => f (t + a) - f t) atTop (𝓝 0)}
              zero_mem' := by simp
              add_mem' := by
                intro a b ha hb
                have h1 : Tendsto (fun t => f (t + a + b) - f (t + a)) atTop (𝓝 0) :=
                  hb.comp (tendsto_atTop_add_const_right atTop a tendsto_id)
                have h2 := h1.add ha
                simp only [add_zero] at h2
                show Tendsto (fun t => f (t + (a + b)) - f t) atTop (𝓝 0)
                refine h2.congr fun t => ?_
                rw [← add_assoc]; ring
              neg_mem' := by
                intro a ha
                have h1 : Tendsto (fun t => f (t + (-a) + a) - f (t + (-a))) atTop (𝓝 0) :=
                  ha.comp (tendsto_atTop_add_const_right atTop (-a) tendsto_id)
                have h2 := h1.neg
                simp only [neg_zero] at h2
                show Tendsto (fun t => f (t + (-a)) - f t) atTop (𝓝 0)
                refine h2.congr fun t => ?_
                rw [neg_add_cancel_right]; ring }
          have hHmem : ∀ a, a ∈ H ↔ Tendsto (fun t => f (t + a) - f t) atTop (𝓝 0) := fun a => Iff.rfl
          have hsH : ∀ r ∈ F.support, r ∈ H := by
            intro r hr
            have : -r ∈ H := by
              rw [hHmem]; simpa [sub_eq_add_neg] using hsupp r hr
            simpa using H.neg_mem this
          have hdense : Dense (H : Set ℝ) := by
            rcases AddSubgroup.dense_or_cyclic H with h | ⟨a, ha⟩
            · exact h
            · exfalso
              refine hnl (if a = 0 then 1 else |a|) ?_ ?_
              · split_ifs with h
                · exact one_pos
                · exact abs_pos.2 h
              · have hS : ∀ᵐ r ∂F, r ∈ F.support := Measure.support_mem_ae
                filter_upwards [hS, hFnn] with r hr hr0
                have hrH := hsH r hr
                rw [ha, AddSubgroup.mem_closure_singleton] at hrH
                obtain ⟨n, hn⟩ := hrH
                by_cases h : a = 0
                · refine ⟨0, ?_⟩
                  rw [← hn, h]; simp
                · refine ⟨n.natAbs, ?_⟩
                  rw [if_neg h, ← abs_of_nonneg hr0, ← hn, zsmul_eq_mul, abs_mul, Nat.cast_natAbs,
                    Int.cast_abs]
          intro a
          rw [Metric.tendsto_atTop]
          intro ε hε
          obtain ⟨b, hbH, hab⟩ := Metric.dense_iff.1 hdense a (ε / (2 * (L + 1))) (by positivity)
          rw [Metric.mem_ball, Real.dist_eq] at hbH
          obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 ((hHmem b).1 hab) (ε / 2) (by positivity)
          refine ⟨N, fun t ht => ?_⟩
          have h1 := hN t ht
          rw [Real.dist_eq, sub_zero] at h1 ⊢
          have h2 : |f (t + a) - f (t + b)| ≤ ε / 2 := by
            have e : |t + a - (t + b)| ≤ ε / (2 * (L + 1)) := by
              have : t + a - (t + b) = -(b - a) := by ring
              rw [this, abs_neg]; exact hbH.le
            have e2 : (L + 1) * (ε / (2 * (L + 1))) = ε / 2 := by field_simp
            have e3 : 0 < ε / (2 * (L + 1)) := by positivity
            have := (hL (t + a) (t + b)).trans (mul_le_mul_of_nonneg_left e hL0)
            linarith only [this, e2, e3]
          have h3 : f (t + a) - f t = (f (t + a) - f (t + b)) + (f (t + b) - f t) := by ring
          rw [h3]
          exact (abs_add_le _ _).trans_lt (by linarith)
        have K2 : ∀ (F : Measure ℝ) [IsProbabilityMeasure F] (hF0 : F (Set.Iio 0) = 0)
          (δ : ℝ) (hδ : 0 < δ) (hFδ : F (Set.Ioi δ) ≠ 0),
          ∃ (σ : ℝ → ℝ) (B L : ℝ), (∀ t, 0 ≤ σ t) ∧ (∀ t, σ t ≤ B) ∧
            (∀ s t, |σ s - σ t| ≤ L * |s - t|) ∧ (∀ t, t < -δ → σ t = 0) ∧
            (∀ t, δ ≤ t → σ t = ∫ r, σ (t - r) ∂F) ∧
            ∀ z p : ℝ → ℝ≥0∞, Measurable z → Measurable p → AntitoneOn z (Set.Ici 0) →
              (∀ t, t < 0 → z t = 0) → (∀ t, t < 0 → p t = 0) → (∀ t, p t ≤ 1) →
              (∀ t, p t = z t + ∫⁻ r, p (t - r) ∂F) →
              ∀ t, p t ≤ ∑' k : ℕ, z (((k - 1 : ℕ) : ℝ) * δ) * ENNReal.ofReal (σ (t - k * δ)) ∧
                ∑' k : ℕ, z (((k + 2 : ℕ) : ℝ) * δ) * ENNReal.ofReal (σ (t - δ - k * δ)) ≤ p t := by
          clear K1
          intro F _ hF0 δ hδ hFδ
          classical
          obtain ⟨T, hT⟩ : ∃ T : (ℝ → ℝ≥0∞) → (ℝ → ℝ≥0∞), T = fun g t => ∫⁻ r, g (t - r) ∂F := ⟨_, rfl⟩
          have hTa : ∀ g t, T g t = ∫⁻ r, g (t - r) ∂F := fun g t => by rw [hT]
          have hTm : ∀ g, Measurable g → Measurable (T g) := by
            intro g hg
            rw [hT]
            exact Measurable.lintegral_prod_right' (f := fun q : ℝ × ℝ => g (q.1 - q.2))
              (hg.comp (measurable_fst.sub measurable_snd))
          have hTim : ∀ g, Measurable g → ∀ n : ℕ, Measurable (T^[n] g) := by
            intro g hg n
            induction n with
            | zero => simpa using hg
            | succ n ih => rw [Function.iterate_succ_apply']; exact hTm _ ih
          have hTmono : Monotone T := by
            intro g h hgh t
            rw [hTa, hTa]
            exact lintegral_mono fun r => hgh _
          have hTshift : ∀ (g : ℝ → ℝ≥0∞) (a : ℝ) (n : ℕ),
              T^[n] (fun t => g (t + a)) = fun t => (T^[n] g) (t + a) := by
            intro g a n
            induction n with
            | zero => rfl
            | succ n ih =>
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
              funext t
              rw [hTa, hTa]
              refine lintegral_congr fun r => ?_
              congr 1; ring
          have hTmul : ∀ (g : ℝ → ℝ≥0∞) (c : ℝ≥0∞), Measurable g → ∀ n : ℕ,
              T^[n] (fun t => c * g t) = fun t => c * (T^[n] g) t := by
            intro g c hg n
            induction n with
            | zero => rfl
            | succ n ih =>
              rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
              funext t
              rw [hTa, hTa, lintegral_const_mul]
              exact (hTim g hg n).comp (measurable_const.sub measurable_id)
          have hTsum : ∀ (G : ℕ → ℝ → ℝ≥0∞), (∀ k, Measurable (G k)) → ∀ n : ℕ,
              T^[n] (fun t => ∑' k, G k t) = fun t => ∑' k, (T^[n] (G k)) t := by
            intro G hG n
            induction n with
            | zero => rfl
            | succ n ih =>
              rw [Function.iterate_succ_apply', ih]
              funext t
              rw [hTa, lintegral_tsum]
              · refine tsum_congr fun k => ?_
                rw [Function.iterate_succ_apply', hTa]
              · intro k
                exact ((hTim _ (hG k) n).comp (measurable_const.sub measurable_id)).aemeasurable
          obtain ⟨U, hU⟩ : ∃ U : (ℝ → ℝ≥0∞) → (ℝ → ℝ≥0∞), U = fun g t => ∑' n : ℕ, (T^[n] g) t :=
            ⟨_, rfl⟩
          have hUa : ∀ g t, U g t = ∑' n : ℕ, (T^[n] g) t := fun g t => by rw [hU]
          have hUm : ∀ g, Measurable g → Measurable (U g) := by
            intro g hg
            rw [hU]
            exact Measurable.ennreal_tsum fun n => hTim g hg n
          have hUmono : Monotone U := by
            intro g h hgh t
            rw [hUa, hUa]
            exact ENNReal.tsum_le_tsum fun n => hTmono.iterate n hgh t
          have hUeq : ∀ g, Measurable g → ∀ t, U g t = g t + T (U g) t := by
            intro g hg t
            have h1 : T (U g) t = ∑' n : ℕ, (T^[n+1] g) t := by
              have := congrFun (hTsum (fun n => T^[n] g) (hTim g hg) 1) t
              rw [hU]
              simp only [Function.iterate_one] at this
              rw [this]
              exact tsum_congr fun n => by rw [Function.iterate_succ_apply']
            rw [h1, hUa, tsum_eq_zero_add' ENNReal.summable]
            rfl
          have hUsum : ∀ (c : ℕ → ℝ≥0∞) (a : ℕ → ℝ) (g : ℝ → ℝ≥0∞), Measurable g → ∀ t,
              U (fun t => ∑' k, c k * g (t + a k)) t = ∑' k, c k * U g (t + a k) := by
            intro c a g hg t
            have hgk : ∀ k, Measurable (fun t => g (t + a k)) := fun k =>
              hg.comp (measurable_id.add_const _)
            rw [hUa]
            have : ∀ n : ℕ, (T^[n] (fun t => ∑' k, c k * g (t + a k))) t
                = ∑' k, c k * (T^[n] g) (t + a k) := by
              intro n
              rw [hTsum (fun k t => c k * g (t + a k)) (fun k => (hgk k).const_mul _) n]
              refine tsum_congr fun k => ?_
              rw [hTmul _ _ (hgk k), hTshift]
            simp_rw [this]
            rw [ENNReal.tsum_comm]
            refine tsum_congr fun k => ?_
            rw [ENNReal.tsum_mul_left, hUa]
          have hFae : ∀ᵐ r ∂F, 0 ≤ r := by
            rw [ae_iff]
            have : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext; simp
            rw [this, hF0]
          -- uniqueness
          obtain ⟨φ, hφ⟩ : ∃ φ : ℝ≥0∞, φ = ∫⁻ r, ENNReal.ofReal (Real.exp (-r)) ∂F := ⟨_, rfl⟩
          have hφ1 : φ < 1 := by
            have h1 : φ ≤ ENNReal.ofReal (Real.exp (-δ)) * F (Set.Ioi δ) + F (Set.Ioi δ)ᶜ := by
              rw [hφ, ← lintegral_add_compl _ (measurableSet_Ioi (a := δ))]
              refine add_le_add ?_ ?_
              · calc _ ≤ ∫⁻ r in Set.Ioi δ, ENNReal.ofReal (Real.exp (-δ)) ∂F := by
                      refine setLIntegral_mono measurable_const fun r hr => ?_
                      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
                      have : δ < r := hr
                      linarith
                  _ = _ := by rw [setLIntegral_const]
              · calc _ ≤ ∫⁻ r in (Set.Ioi δ)ᶜ, 1 ∂F := by
                      refine lintegral_mono_ae (ae_restrict_of_ae ?_)
                      filter_upwards [hFae] with r hr
                      rw [ENNReal.ofReal_le_one, Real.exp_le_one_iff]
                      linarith
                  _ = _ := by simp
            have h2 : ENNReal.ofReal (Real.exp (-δ)) * F (Set.Ioi δ) < F (Set.Ioi δ) := by
              have : ENNReal.ofReal (Real.exp (-δ)) < 1 := by
                rw [ENNReal.ofReal_lt_one, Real.exp_lt_one_iff]; linarith
              calc _ < 1 * F (Set.Ioi δ) :=
                    ENNReal.mul_lt_mul_left hFδ (measure_ne_top _ _) this
                _ = _ := one_mul _
            calc φ ≤ _ := h1
              _ < F (Set.Ioi δ) + F (Set.Ioi δ)ᶜ :=
                ENNReal.add_lt_add_right (measure_ne_top _ _) h2
              _ = 1 := by rw [measure_add_measure_compl measurableSet_Ioi, measure_univ]
          have hTexp : ∀ n : ℕ, T^[n] (fun t => ENNReal.ofReal (Real.exp t))
              = fun t => φ ^ n * ENNReal.ofReal (Real.exp t) := by
            intro n
            induction n with
            | zero => simp
            | succ n ih =>
              rw [Function.iterate_succ_apply', ih]
              funext t
              rw [hTa]
              have : ∀ r : ℝ, φ ^ n * ENNReal.ofReal (Real.exp (t - r))
                  = (φ ^ n * ENNReal.ofReal (Real.exp t)) * ENNReal.ofReal (Real.exp (-r)) := by
                intro r
                rw [sub_eq_add_neg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le, mul_assoc]
              simp_rw [this]
              rw [lintegral_const_mul _ (by fun_prop), ← hφ, pow_succ]
              ring
          have huniq : ∀ z p : ℝ → ℝ≥0∞, Measurable z → Measurable p →
              (∀ t, t < 0 → p t = 0) → (∀ t, p t ≤ 1) →
              (∀ t, p t = z t + ∫⁻ r, p (t - r) ∂F) → ∀ t, p t = U z t := by
            intro z p hz hp hp0 hp1 heq t
            have hadd : ∀ n : ℕ, ∀ t, p t = ∑ k ∈ Finset.range n, (T^[k] z) t + (T^[n] p) t := by
              intro n
              induction n with
              | zero => intro t; simp
              | succ n ih =>
                intro t
                rw [Finset.sum_range_succ, ih t, add_assoc]
                congr 1
                have hpe : p = fun t => z t + T p t := by
                  funext t; rw [heq t, hTa]
                have haux : ∀ m : ℕ, T^[m] (fun t => z t + T p t) = fun t => (T^[m] z) t + (T^[m+1] p) t := by
                  intro m
                  induction m with
                  | zero => rfl
                  | succ m ihm =>
                    rw [Function.iterate_succ_apply', ihm]
                    funext t
                    rw [hTa, lintegral_add_left (show Measurable fun r => T^[m] z (t - r) from (hTim z hz m).comp (measurable_const.sub measurable_id)),
                      Function.iterate_succ_apply' T m z, Function.iterate_succ_apply' T (m+1) p, hTa, hTa]
                have := congrFun (haux n) t
                rw [← hpe] at this
                exact this
            have hpe : p ≤ fun t => ENNReal.ofReal (Real.exp t) := by
              intro t
              by_cases ht : t < 0
              · rw [hp0 t ht]; exact zero_le
              · refine (hp1 t).trans ?_
                show (1 : ℝ≥0∞) ≤ ENNReal.ofReal (Real.exp t)
                rw [ENNReal.one_le_ofReal, Real.one_le_exp_iff]
                exact not_lt.1 ht
            apply le_antisymm
            · have hle : ∀ n : ℕ, p t ≤ U z t + φ ^ n * ENNReal.ofReal (Real.exp t) := by
                intro n
                rw [hadd n t]
                refine add_le_add ?_ ?_
                · rw [hUa]; exact ENNReal.sum_le_tsum _
                · have := hTmono.iterate n hpe t
                  rwa [hTexp n] at this
              have hlim : Tendsto (fun n : ℕ => U z t + φ ^ n * ENNReal.ofReal (Real.exp t)) atTop
                  (𝓝 (U z t + 0 * ENNReal.ofReal (Real.exp t))) := by
                refine tendsto_const_nhds.add ?_
                exact ENNReal.Tendsto.mul_const
                  (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hφ1) (Or.inr ENNReal.ofReal_ne_top)
              rw [zero_mul, add_zero] at hlim
              exact ge_of_tendsto' hlim hle
            · rw [hUa, ENNReal.tsum_eq_iSup_nat]
              refine iSup_le fun n => ?_
              rw [hadd n t]
              exact le_self_add
          -- V
          obtain ⟨χ, hχ⟩ : ∃ χ : ℝ → ℝ≥0∞, χ = (Set.Ico 0 δ).indicator (fun _ => 1) := ⟨_, rfl⟩
          have hχm : Measurable χ := by
            rw [hχ]; exact measurable_const.indicator measurableSet_Ico
          have hχ1 : ∀ u, 0 ≤ u → u < δ → χ u = 1 := by
            intro u h1 h2; rw [hχ]; exact Set.indicator_of_mem (show u ∈ Set.Ico 0 δ from ⟨h1, h2⟩) _
          have hχ0 : ∀ u, ¬ (0 ≤ u ∧ u < δ) → χ u = 0 := by
            intro u h; rw [hχ]; exact Set.indicator_of_notMem (show u ∉ Set.Ico 0 δ from h) _
          obtain ⟨V, hV⟩ : ∃ V : ℝ → ℝ≥0∞, V = U χ := ⟨_, rfl⟩
          have hVm : Measurable V := by rw [hV]; exact hUm _ hχm
          obtain ⟨C, hC⟩ : ∃ C : ℝ≥0∞, C = (F (Set.Ioi δ))⁻¹ := ⟨_, rfl⟩
          have hCtop : C ≠ ∞ := by rw [hC]; exact ENNReal.inv_ne_top.2 hFδ
          have hVb : ∀ t, V t ≤ C * (if t < 0 then 0 else 1) := by
            intro t
            obtain ⟨w, hw⟩ : ∃ w : ℝ → ℝ≥0∞, w = fun t => if t < 0 then 0 else F (Set.Ioi t) := ⟨_, rfl⟩
            have hwm : Measurable w := by
              rw [hw]
              refine Measurable.ite measurableSet_Iio measurable_const ?_
              exact Antitone.measurable fun a b hab => measure_mono (Set.Ioi_subset_Ioi hab)
            have h1 := huniq w (fun t => if t < 0 then 0 else 1) hwm
              (Measurable.ite measurableSet_Iio measurable_const measurable_const)
              (fun t ht => by simp [ht]) (fun t => by split_ifs <;> simp) (by
                intro t
                have h2 : ∫⁻ r, (if t - r < 0 then (0:ℝ≥0∞) else 1) ∂F = F (Set.Iic t) := by
                  rw [← lintegral_indicator_one measurableSet_Iic]
                  refine lintegral_congr fun r => ?_
                  by_cases h : r ≤ t
                  · rw [Set.indicator_of_mem (show r ∈ Set.Iic t from h), if_neg (by linarith)]; rfl
                  · rw [Set.indicator_of_notMem (show r ∉ Set.Iic t from h),
                      if_pos (by linarith [not_le.1 h])]
                simp only [hw]
                rw [h2]
                by_cases ht : t < 0
                · rw [if_pos ht, if_pos ht, zero_add]
                  refine (measure_mono_null ?_ hF0).symm
                  intro r hr
                  exact lt_of_le_of_lt hr ht
                · rw [if_neg ht, if_neg ht, ← Set.compl_Iic, add_comm,
                    measure_add_measure_compl measurableSet_Iic, measure_univ]) t
            rw [h1, hV, hC]
            have h3 : (fun t => F (Set.Ioi δ) * χ t) ≤ w := by
              intro t
              show F (Set.Ioi δ) * χ t ≤ w t
              by_cases h : 0 ≤ t ∧ t < δ
              · rw [hχ1 t h.1 h.2, mul_one, hw]
                simp only
                rw [if_neg (not_lt.2 h.1)]
                exact measure_mono (Set.Ioi_subset_Ioi h.2.le)
              · rw [hχ0 t h, mul_zero]; exact zero_le
            have h4 := hUmono h3 t
            have h5 : U (fun t => F (Set.Ioi δ) * χ t) t = F (Set.Ioi δ) * U χ t := by
              rw [hUa, hUa, ← ENNReal.tsum_mul_left]
              exact tsum_congr fun n => by rw [hTmul _ _ hχm]
            rw [h5] at h4
            calc U χ t = (F (Set.Ioi δ))⁻¹ * (F (Set.Ioi δ) * U χ t) := by
                  rw [← mul_assoc, ENNReal.inv_mul_cancel hFδ (measure_ne_top _ _), one_mul]
              _ ≤ _ := by gcongr
          have hVC : ∀ t, V t ≤ C := fun t => (hVb t).trans (by split_ifs <;> simp)
          have hVneg : ∀ t, t < 0 → V t = 0 := by
            intro t ht
            have := hVb t
            rw [if_pos ht, mul_zero] at this
            exact le_antisymm this zero_le
          have hVeq : ∀ t, V t = χ t + ∫⁻ r, V (t - r) ∂F := by
            intro t
            have := hUeq χ hχm t
            rw [hTa, ← hV] at this
            exact this
          -- s
          obtain ⟨s, hs⟩ : ∃ s : ℝ → ℝ≥0∞, s = fun t => ∫⁻ x in Set.Ico 0 δ, V (t + x) := ⟨_, rfl⟩
          have hsa : ∀ t, s t = ∫⁻ x in Set.Ico 0 δ, V (t + x) := fun t => by rw [hs]
          have hsb : ∀ t, s t = ∫⁻ y in Set.Ico t (t + δ), V y := by
            intro t
            rw [hsa, ← lintegral_indicator measurableSet_Ico, ← lintegral_indicator measurableSet_Ico,
              ← lintegral_add_left_eq_self ((Set.Ico t (t + δ)).indicator V) t]
            refine lintegral_congr fun x => ?_
            by_cases h : x ∈ Set.Ico 0 δ
            · rw [Set.indicator_of_mem h, Set.indicator_of_mem]
              exact ⟨by linarith [h.1], by linarith [h.2]⟩
            · rw [Set.indicator_of_notMem h, Set.indicator_of_notMem]
              exact fun h' => h ⟨by linarith [h'.1], by linarith [h'.2]⟩
          have hsm : Measurable s := by
            rw [hs]
            exact Measurable.lintegral_prod_right' (ν := volume.restrict (Set.Ico 0 δ))
              (f := fun q : ℝ × ℝ => V (q.1 + q.2))
              (hVm.comp (measurable_fst.add measurable_snd))
          have hI : ∀ a b : ℝ, ∫⁻ y in Set.Ico a b, V y ≤ C * ENNReal.ofReal (b - a) := by
            intro a b
            calc _ ≤ ∫⁻ y in Set.Ico a b, C := lintegral_mono fun y => hVC y
              _ = _ := by rw [setLIntegral_const, Real.volume_Ico]
          have hsC : ∀ t, s t ≤ C * ENNReal.ofReal δ := by
            intro t
            rw [hsb]
            refine (hI _ _).trans (by simp)
          have hstop : ∀ t, s t ≠ ∞ := fun t =>
            ne_top_of_le_ne_top (ENNReal.mul_ne_top hCtop ENNReal.ofReal_ne_top) (hsC t)
          have hsneg : ∀ t, t < -δ → s t = 0 := by
            intro t ht
            rw [hsa]
            rw [setLIntegral_congr_fun (g := fun _ => 0) measurableSet_Ico]
            · simp
            · intro x hx
              exact hVneg _ (by linarith [hx.2])
          have hseq : ∀ t, δ ≤ t → s t = ∫⁻ r, s (t - r) ∂F := by
            intro t ht
            rw [hsa]
            have : ∀ x ∈ Set.Ico 0 δ, V (t + x) = ∫⁻ r, V (t + x - r) ∂F := by
              intro x hx
              rw [hVeq (t + x), hχ0, zero_add]
              rintro ⟨-, h⟩
              linarith [hx.1]
            rw [setLIntegral_congr_fun measurableSet_Ico this, lintegral_lintegral_swap]
            · refine lintegral_congr fun r => ?_
              rw [hsa]
              refine lintegral_congr fun x => ?_
              congr 1; ring
            · exact (hVm.comp ((measurable_const.add measurable_fst).sub measurable_snd)).aemeasurable
          have hsL1 : ∀ a b, a ≤ b → s b ≤ s a + C * ENNReal.ofReal (b - a) := by
            intro a b hab
            rw [hsb b, hsb a]
            calc _ ≤ ∫⁻ y in Set.Ico a (a + δ) ∪ Set.Ico (a + δ) (b + δ), V y := by
                  refine lintegral_mono_set fun y hy => ?_
                  by_cases h : y < a + δ
                  · exact Or.inl ⟨by linarith [hy.1], h⟩
                  · exact Or.inr ⟨not_lt.1 h, hy.2⟩
              _ ≤ _ := lintegral_union_le _ _ _
              _ ≤ _ := by
                refine add_le_add le_rfl ((hI _ _).trans ?_)
                rw [show b + δ - (a + δ) = b - a by ring]
          have hsL2 : ∀ a b, a ≤ b → s a ≤ s b + C * ENNReal.ofReal (b - a) := by
            intro a b hab
            rw [hsb b, hsb a]
            calc _ ≤ ∫⁻ y in Set.Ico b (b + δ) ∪ Set.Ico a b, V y := by
                  refine lintegral_mono_set fun y hy => ?_
                  by_cases h : y < b
                  · exact Or.inr ⟨hy.1, h⟩
                  · exact Or.inl ⟨not_lt.1 h, by linarith [hy.2]⟩
              _ ≤ _ := lintegral_union_le _ _ _
              _ ≤ _ := add_le_add le_rfl (hI _ _)
          have hreal : ∀ a b x : ℝ, 0 ≤ x → s a ≤ s b + C * ENNReal.ofReal x →
              (s a).toReal - (s b).toReal ≤ C.toReal * x := by
            intro a b x hx h
            have h1 := ENNReal.toReal_mono (ENNReal.add_ne_top.2
              ⟨hstop b, ENNReal.mul_ne_top hCtop ENNReal.ofReal_ne_top⟩) h
            rw [ENNReal.toReal_add (hstop b) (ENNReal.mul_ne_top hCtop ENNReal.ofReal_ne_top),
              ENNReal.toReal_mul, ENNReal.toReal_ofReal hx] at h1
            linarith
          have hδe : ENNReal.ofReal δ ≠ 0 := by simpa using hδ
          have hσe : ∀ t, ENNReal.ofReal ((s t).toReal / δ) = s t / ENNReal.ofReal δ := by
            intro t
            rw [ENNReal.ofReal_div_of_pos hδ, ENNReal.ofReal_toReal (hstop t)]
          refine ⟨fun t => (s t).toReal / δ, C.toReal, C.toReal / δ, fun t => by positivity, ?_, ?_, ?_,
            ?_, ?_⟩
          · intro t
            rw [div_le_iff₀ hδ]
            have := ENNReal.toReal_mono (ENNReal.mul_ne_top hCtop ENNReal.ofReal_ne_top) (hsC t)
            rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hδ.le] at this
          · intro a b
            have key : |(s a).toReal - (s b).toReal| ≤ C.toReal * |a - b| := by
              rcases le_total a b with hab | hab
              · rw [abs_sub_comm a b, abs_of_nonneg (sub_nonneg.2 hab), abs_le]
                have h1 := hreal _ _ _ (sub_nonneg.2 hab) (hsL1 a b hab)
                have h2 := hreal _ _ _ (sub_nonneg.2 hab) (hsL2 a b hab)
                constructor <;> linarith
              · rw [abs_of_nonneg (sub_nonneg.2 hab), abs_le]
                have h1 := hreal _ _ _ (sub_nonneg.2 hab) (hsL1 b a hab)
                have h2 := hreal _ _ _ (sub_nonneg.2 hab) (hsL2 b a hab)
                constructor <;> linarith
            simp only
            rw [← sub_div, abs_div, abs_of_pos hδ, div_mul_eq_mul_div]
            gcongr
          · intro t ht
            simp [hsneg t ht]
          · intro t ht
            simp only
            rw [integral_div, integral_toReal, ← hseq t ht]
            · exact (hsm.comp (measurable_const.sub measurable_id)).aemeasurable
            · exact Eventually.of_forall fun r => (hstop _).lt_top
          · intro z p hzm hpm hza hz0 hp0 hp1 heq t
            have hp := huniq z p hzm hpm hp0 hp1 heq t
            simp only
            have hconv : ∀ (c : ℕ → ℝ≥0∞) (a : ℕ → ℝ),
                ∑' k, c k * ENNReal.ofReal ((s (t + a k)).toReal / δ)
                  = (∫⁻ x in Set.Ico 0 δ, ∑' k, c k * V (t + (a k + x))) / ENNReal.ofReal δ := by
              intro c a
              rw [lintegral_tsum, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
              · refine tsum_congr fun k => ?_
                rw [hσe, div_eq_mul_inv, lintegral_const_mul, hsa, mul_assoc]
                · simp only [add_assoc]
                · exact hVm.comp (measurable_const.add (measurable_const.add measurable_id))
              · intro k
                exact ((hVm.comp (measurable_const.add (measurable_const.add measurable_id))).const_mul
                  _).aemeasurable
            have hconst : (∫⁻ x in Set.Ico 0 δ, p t) / ENNReal.ofReal δ = p t := by
              rw [setLIntegral_const, Real.volume_Ico, sub_zero]
              exact ENNReal.mul_div_cancel_right hδe ENNReal.ofReal_ne_top
            constructor
            · have h1 := hconv (fun k => z (((k - 1 : ℕ) : ℝ) * δ)) (fun k => -(k * δ))
              simp only [← sub_eq_add_neg] at h1
              rw [h1]
              rw [← hconst]
              refine ENNReal.div_le_div_right ?_ _
              refine setLIntegral_mono' measurableSet_Ico fun x hx => ?_
              rw [hp, hV, ← hUsum _ _ _ hχm]
              refine hUmono (fun u => ?_) t
              by_cases hu : u < 0
              · rw [hz0 u hu]; exact zero_le
              · push_neg at hu
                have hv : 0 ≤ u + x := by linarith [hx.1]
                have hk1 : (⌊(u + x) / δ⌋₊ : ℝ) * δ ≤ u + x := by
                  rw [← le_div_iff₀ hδ]; exact Nat.floor_le (by positivity)
                have hk2 : u + x < ((⌊(u + x) / δ⌋₊ : ℝ) + 1) * δ := by
                  rw [← div_lt_iff₀ hδ]; exact Nat.lt_floor_add_one _
                generalize ⌊(u + x) / δ⌋₊ = k0 at hk1 hk2
                refine le_trans ?_ (ENNReal.le_tsum k0)
                rw [hχ1 _ (by linarith) (by linarith), mul_one]
                have hle : ((k0 - 1 : ℕ) : ℝ) * δ ≤ u := by
                  rcases Nat.eq_zero_or_pos k0 with h | h
                  · subst h; simpa using hu
                  · rw [Nat.cast_sub h]; push_cast; linarith [hx.2]
                exact hza (show (0:ℝ) ≤ _ by positivity) hu hle
            · have h1 := hconv (fun k => z (((k + 2 : ℕ) : ℝ) * δ)) (fun k => -δ - k * δ)
              have h2 : ∀ k : ℕ, t + (-δ - k * δ) = t - δ - k * δ := fun k => by ring
              simp only [h2] at h1
              rw [h1]
              refine le_trans ?_ hconst.le
              refine ENNReal.div_le_div_right ?_ _
              refine setLIntegral_mono' measurableSet_Ico fun x hx => ?_
              rw [hp, hV, ← hUsum _ _ _ hχm]
              refine hUmono (fun u => ?_) t
              show ∑' k : ℕ, z (((k + 2 : ℕ) : ℝ) * δ) * χ (u + (-δ - k * δ + x)) ≤ z u
              by_cases hv : u - δ + x < 0
              · refine le_trans (le_of_eq ?_) zero_le
                rw [ENNReal.tsum_eq_zero]
                intro k
                rw [hχ0, mul_zero]
                rintro ⟨h, -⟩
                have : 0 ≤ (k:ℝ) * δ := by positivity
                linarith
              · push_neg at hv
                have hk1 : (⌊(u - δ + x) / δ⌋₊ : ℝ) * δ ≤ u - δ + x := by
                  rw [← le_div_iff₀ hδ]; exact Nat.floor_le (by positivity)
                have hk2 : u - δ + x < ((⌊(u - δ + x) / δ⌋₊ : ℝ) + 1) * δ := by
                  rw [← div_lt_iff₀ hδ]; exact Nat.lt_floor_add_one _
                generalize ⌊(u - δ + x) / δ⌋₊ = k0 at hk1 hk2
                have hu : 0 ≤ u := by
                  have : 0 ≤ (k0:ℝ) * δ := by positivity
                  linarith [hx.2]
                rw [tsum_eq_single k0]
                · rw [hχ1 _ (by linarith) (by linarith), mul_one]
                  refine hza hu (show (0:ℝ) ≤ _ by positivity) ?_
                  push_cast
                  linarith [hx.1]
                · intro k hk
                  rw [hχ0, mul_zero]
                  rintro ⟨h3, h4⟩
                  apply hk
                  have h5 : (k:ℝ) * δ < ((k0:ℝ) + 1) * δ := by linarith
                  have h6 : (k0:ℝ) * δ < ((k:ℝ) + 1) * δ := by linarith
                  have h7 := lt_of_mul_lt_mul_right h5 hδ.le
                  have h8 := lt_of_mul_lt_mul_right h6 hδ.le
                  have h9 : k < k0 + 1 := by exact_mod_cast h7
                  have h10 : k0 < k + 1 := by exact_mod_cast h8
                  omega
        have K3 : ∀ (F : Measure ℝ) [IsProbabilityMeasure F] (hF0 : F (Set.Iio 0) = 0)
          (hpos : ∃ c : ℝ, 0 < c ∧ F (Set.Ioi c) ≠ 0)
          (hσ : ∀ δ : ℝ, 0 < δ → F (Set.Ioi δ) ≠ 0 →
            ∃ (σ : ℝ → ℝ) (B : ℝ), (∀ t, 0 ≤ σ t) ∧ (∀ t, σ t ≤ B) ∧
            (∀ a : ℝ, Tendsto (fun t => σ (t + a) - σ t) atTop (𝓝 0)) ∧
            ∀ z p : ℝ → ℝ≥0∞, Measurable z → Measurable p → AntitoneOn z (Set.Ici 0) →
              (∀ t, t < 0 → z t = 0) → (∀ t, t < 0 → p t = 0) → (∀ t, p t ≤ 1) →
              (∀ t, p t = z t + ∫⁻ r, p (t - r) ∂F) →
              ∀ t, p t ≤ ∑' k : ℕ, z (((k - 1 : ℕ) : ℝ) * δ) * ENNReal.ofReal (σ (t - k * δ)) ∧
                ∑' k : ℕ, z (((k + 2 : ℕ) : ℝ) * δ) * ENNReal.ofReal (σ (t - δ - k * δ)) ≤ p t)
          (z p : ℝ → ℝ≥0∞) (hzm : Measurable z) (hpm : Measurable p)
          (hza : AntitoneOn z (Set.Ici 0)) (hz0 : ∀ t, t < 0 → z t = 0) (hp0 : ∀ t, t < 0 → p t = 0)
          (hp1 : ∀ t, p t ≤ 1) (heq : ∀ t, p t = z t + ∫⁻ r, p (t - r) ∂F)
          (hzint : ∫⁻ t in Set.Ioi 0, z t < ∞),
          Tendsto p atTop (𝓝 ((∫⁻ t in Set.Ioi 0, z t) / ∫⁻ r, ENNReal.ofReal r ∂F)) := by
          clear K1 K2
          intro F _ hF0 hpos hσ z p hzm hpm hza hz0 hp0 hp1 heq hzint
          classical
          set m : ℝ≥0∞ := ∫⁻ r, ENNReal.ofReal r ∂F with hm
          have hae0 : ∀ᵐ r ∂F, 0 ≤ r := by
            rw [ae_iff]
            have : {a : ℝ | ¬ 0 ≤ a} = Set.Iio 0 := by ext; simp
            rw [this]; exact hF0
          -- the general asymptotic bounds
          have gen : ∀ δ : ℝ, 0 < δ → F (Set.Ioi δ) ≠ 0 → ∃ s : ℝ → ℝ, (∀ t, 0 ≤ s t) ∧
              ∀ z p : ℝ → ℝ≥0∞, Measurable z → Measurable p → AntitoneOn z (Set.Ici 0) →
                (∀ t, t < 0 → z t = 0) → (∀ t, t < 0 → p t = 0) → (∀ t, p t ≤ 1) →
                (∀ t, p t = z t + ∫⁻ r, p (t - r) ∂F) →
                (∫⁻ t in Set.Ioi 0, z t < ∞ → ∀ ε > 0, ∀ᶠ t in atTop,
                  (p t).toReal ≤ ((∫⁻ t in Set.Ioi 0, z t).toReal + 2 * δ) * s t + ε) ∧
                (∀ N : ℝ, (0 < N → ENNReal.ofReal N < ∫⁻ t in Set.Ioi 0, z t) → ∀ ε > 0, ∀ᶠ t in atTop,
                  (N - 2 * δ) * s t ≤ (p t).toReal + ε) := by
            intro δ hδ hFδ
            obtain ⟨σ, B, hσ0, hσB, hσa, hsand⟩ := hσ δ hδ hFδ
            have tann : ∀ (c : ℕ → ℝ≥0∞) (b : ℕ → ℝ), ∑' k, c k ≠ ∞ →
                Tendsto (fun t => (∑' k, c k * ENNReal.ofReal (σ (t - b k))).toReal
                  - (∑' k, c k).toReal * σ t) atTop (𝓝 0) := by
              intro c b hc
              have hck : ∀ k, c k ≠ ∞ := fun k => ENNReal.ne_top_of_tsum_ne_top hc k
              have hsum : Summable fun k => (c k).toReal := ENNReal.summable_toReal hc
              have hs1 : ∀ t, Summable fun k => (c k).toReal * σ (t - b k) := fun t =>
                Summable.of_nonneg_of_le (fun k => mul_nonneg ENNReal.toReal_nonneg (hσ0 _))
                  (fun k => mul_le_mul_of_nonneg_left (hσB _) ENNReal.toReal_nonneg) (hsum.mul_right B)
              have e1 : ∀ t, (∑' k, c k * ENNReal.ofReal (σ (t - b k))).toReal
                  - (∑' k, c k).toReal * σ t = ∑' k, (c k).toReal * (σ (t - b k) - σ t) := by
                intro t
                rw [ENNReal.tsum_toReal_eq (fun k => ENNReal.mul_ne_top (hck k) ENNReal.ofReal_ne_top),
                  ENNReal.tsum_toReal_eq hck, ← tsum_mul_right]
                simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hσ0 _)]
                rw [← (hs1 t).tsum_sub (hsum.mul_right (σ t))]
                simp only [mul_sub]
              simp only [e1]
              have : (0 : ℝ) = ∑' k : ℕ, (0 : ℝ) := by simp
              rw [this]
              refine tendsto_tsum_of_dominated_convergence (bound := fun k => (c k).toReal * B)
                (hsum.mul_right B) ?_ ?_
              · intro k
                have h1 := (hσa (-(b k))).const_mul (c k).toReal
                simpa [sub_eq_add_neg] using h1
              · refine Eventually.of_forall fun t k => ?_
                rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
                refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
                rw [abs_le]
                constructor <;> linarith only [hσ0 (t - b k), hσB (t - b k), hσ0 t, hσB t]
            refine ⟨fun t => σ t / δ, fun t => div_nonneg (hσ0 t) hδ.le, ?_⟩
            intro z p hzm hpm hza hz0 hp0 hp1 heq
            have hz1 : ∀ t, z t ≤ 1 := fun t => by
              refine le_trans ?_ (hp1 t)
              rw [heq t]; exact le_self_add
            -- Riemann sums
            have hcell : ∀ t : ℝ, 0 < t → ∃ k : ℕ, t ∈ Set.Ico ((k : ℝ) * δ) ((k + 1 : ℝ) * δ) := by
              intro t ht
              refine ⟨⌊t / δ⌋₊, ?_, ?_⟩
              · have := Nat.floor_le (div_nonneg ht.le hδ.le)
                rwa [le_div_iff₀ hδ] at this
              · have := Nat.lt_floor_add_one (t / δ)
                rwa [div_lt_iff₀ hδ] at this
            have hvol : ∀ k : ℕ, (volume.restrict (Set.Ioi (0:ℝ))) (Set.Ico ((k : ℝ) * δ) ((k + 1 : ℝ) * δ))
                = ENNReal.ofReal δ := by
              intro k
              have hk : (0:ℝ) ≤ k * δ := by positivity
              rw [Measure.restrict_apply measurableSet_Ico]
              apply le_antisymm
              · refine (measure_mono Set.inter_subset_left).trans ?_
                rw [Real.volume_Ico]
                apply le_of_eq; congr 1; ring
              · have : Set.Ioo ((k : ℝ) * δ) ((k + 1 : ℝ) * δ) ⊆
                    Set.Ico ((k : ℝ) * δ) ((k + 1 : ℝ) * δ) ∩ Set.Ioi 0 := fun x hx =>
                  ⟨⟨hx.1.le, hx.2⟩, lt_of_le_of_lt hk hx.1⟩
                refine le_trans ?_ (measure_mono this)
                rw [Real.volume_Ioo]
                apply le_of_eq; congr 1; ring
            have hint : ∀ c : ℕ → ℝ≥0∞, ∫⁻ t in Set.Ioi (0:ℝ), ∑' k : ℕ,
                (Set.Ico ((k : ℝ) * δ) ((k + 1 : ℝ) * δ)).indicator (fun _ => c k) t
                = ENNReal.ofReal δ * ∑' k, c k := by
              intro c
              rw [lintegral_tsum (fun k => ((measurable_const.indicator measurableSet_Ico)).aemeasurable)]
              rw [← ENNReal.tsum_mul_left]
              congr 1; ext k
              rw [lintegral_indicator_const measurableSet_Ico, hvol, mul_comm]
            have hup : ∫⁻ t in Set.Ioi (0:ℝ), z t ≤ ENNReal.ofReal δ * ∑' k : ℕ, z ((k:ℝ) * δ) := by
              rw [← hint]
              refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
              obtain ⟨k, hk⟩ := hcell t ht
              refine le_trans ?_ (ENNReal.le_tsum k)
              rw [Set.indicator_of_mem hk]
              exact hza (Set.mem_Ici.2 (by positivity)) (Set.mem_Ici.2 (le_of_lt ht)) hk.1
            have hlow : ENNReal.ofReal δ * ∑' k : ℕ, z (((k:ℝ) + 1) * δ) ≤ ∫⁻ t in Set.Ioi (0:ℝ), z t := by
              rw [← hint]
              refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
              obtain ⟨k, hk⟩ := hcell t ht
              rw [tsum_eq_single k]
              · rw [Set.indicator_of_mem hk]
                exact hza (Set.mem_Ici.2 (le_of_lt ht)) (Set.mem_Ici.2 (by positivity)) hk.2.le
              · intro j hj
                apply Set.indicator_of_notMem
                intro hj'
                apply hj
                have h1 : (j:ℝ) * δ < (k + 1 : ℝ) * δ := lt_of_le_of_lt hj'.1 hk.2
                have h2 : (k:ℝ) * δ < (j + 1 : ℝ) * δ := lt_of_le_of_lt hk.1 hj'.2
                have h1' := lt_of_mul_lt_mul_right h1 hδ.le
                have h2' := lt_of_mul_lt_mul_right h2 hδ.le
                have h3 : j < k + 1 := by exact_mod_cast h1'
                have h4 : k < j + 1 := by exact_mod_cast h2'
                omega
            have hδ' : ENNReal.ofReal δ ≠ 0 := by simpa using hδ
            have hZp : ENNReal.ofReal δ * ∑' k : ℕ, z (((k - 1 : ℕ) : ℝ) * δ) ≤
                (∫⁻ t in Set.Ioi (0:ℝ), z t) + ENNReal.ofReal (2 * δ) := by
              rw [tsum_eq_zero_add' ENNReal.summable, tsum_eq_zero_add' ENNReal.summable]
              have h2 : ENNReal.ofReal (2 * δ) = ENNReal.ofReal δ * 1 + ENNReal.ofReal δ * 1 := by
                rw [mul_one, ← ENNReal.ofReal_add hδ.le hδ.le]; congr 1; ring
              have h3 : ∀ k : ℕ, z (((k + 1 + 1 - 1 : ℕ) : ℝ) * δ) = z (((k:ℝ) + 1) * δ) := by
                intro k
                have : k + 1 + 1 - 1 = k + 1 := by omega
                rw [this]; push_cast; rfl
              simp only [h3]
              rw [mul_add, mul_add, h2, ← add_assoc, add_comm (∫⁻ t in Set.Ioi (0:ℝ), z t)]
              refine add_le_add (add_le_add ?_ ?_) hlow
              · exact mul_le_mul_right (hz1 _) _
              · exact mul_le_mul_right (hz1 _) _
            have hZm : ∫⁻ t in Set.Ioi (0:ℝ), z t ≤
                ENNReal.ofReal δ * ∑' k : ℕ, z (((k + 2 : ℕ) : ℝ) * δ) + ENNReal.ofReal (2 * δ) := by
              refine hup.trans ?_
              rw [tsum_eq_zero_add' ENNReal.summable, tsum_eq_zero_add' ENNReal.summable]
              have h2 : ENNReal.ofReal (2 * δ) = ENNReal.ofReal δ * 1 + ENNReal.ofReal δ * 1 := by
                rw [mul_one, ← ENNReal.ofReal_add hδ.le hδ.le]; congr 1; ring
              rw [mul_add, mul_add, h2, ← add_assoc, add_comm (ENNReal.ofReal δ * ∑' k : ℕ, z (((k + 2 : ℕ) : ℝ) * δ))]
              refine add_le_add (add_le_add ?_ ?_) (le_of_eq rfl)
              · exact mul_le_mul_right (hz1 _) _
              · exact mul_le_mul_right (hz1 _) _
            constructor
            · intro hfin ε hε
              have hfin2 : ∑' k : ℕ, z (((k - 1 : ℕ) : ℝ) * δ) ≠ ∞ := by
                intro htop
                rw [htop, ENNReal.mul_top hδ'] at hZp
                exact absurd hZp (not_le.2 (ENNReal.add_lt_top.2 ⟨hfin, ENNReal.ofReal_lt_top⟩))
              have hr : δ * (∑' k : ℕ, z (((k - 1 : ℕ) : ℝ) * δ)).toReal ≤
                  (∫⁻ t in Set.Ioi (0:ℝ), z t).toReal + 2 * δ := by
                have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin.ne, ENNReal.ofReal_ne_top⟩) hZp
                rw [ENNReal.toReal_mul, ENNReal.toReal_add hfin.ne ENNReal.ofReal_ne_top,
                  ENNReal.toReal_ofReal hδ.le, ENNReal.toReal_ofReal (by positivity)] at this
                exact this
              have ht := tann (fun k : ℕ => z (((k - 1 : ℕ) : ℝ) * δ)) (fun k => k * δ) hfin2
              have hev := (tendsto_order.1 ht).2 ε hε
              filter_upwards [hev] with t ht'
              have hple := (hsand z p hzm hpm hza hz0 hp0 hp1 heq t).1
              have hne : ∑' k : ℕ, z (((k - 1 : ℕ) : ℝ) * δ) * ENNReal.ofReal (σ (t - k * δ)) ≠ ∞ := by
                refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hfin2 (ENNReal.ofReal_ne_top (r := B))) ?_
                rw [← ENNReal.tsum_mul_right]
                exact ENNReal.tsum_le_tsum fun k => mul_le_mul_right (ENNReal.ofReal_le_ofReal (hσB _)) _
              have h1 := ENNReal.toReal_mono hne hple
              have h2 : (∑' k : ℕ, z (((k - 1 : ℕ) : ℝ) * δ)).toReal * σ t ≤
                  ((∫⁻ t in Set.Ioi (0:ℝ), z t).toReal + 2 * δ) * (σ t / δ) := by
                rw [mul_div_assoc', le_div_iff₀ hδ]
                linarith only [mul_le_mul_of_nonneg_right hr (hσ0 t)]
              linarith only [h1, h2, ht']
            · intro N hN ε hε
              by_cases hNpos : 0 < N
              swap
              · refine Eventually.of_forall fun t => ?_
                have : (N - 2 * δ) * (σ t / δ) ≤ 0 :=
                  mul_nonpos_of_nonpos_of_nonneg (by linarith) (div_nonneg (hσ0 t) hδ.le)
                have h2 : 0 ≤ (p t).toReal := ENNReal.toReal_nonneg
                linarith
              have hN' := hN hNpos
              have hlt := lt_of_lt_of_le hN' hZm
              have htd : Tendsto (fun n => ENNReal.ofReal δ * ∑ k ∈ Finset.range n, z (((k + 2 : ℕ) : ℝ) * δ)
                  + ENNReal.ofReal (2 * δ)) atTop
                  (𝓝 (ENNReal.ofReal δ * ∑' k : ℕ, z (((k + 2 : ℕ) : ℝ) * δ) + ENNReal.ofReal (2 * δ))) := by
                refine Tendsto.add ?_ tendsto_const_nhds
                exact ENNReal.Tendsto.const_mul (ENNReal.tendsto_nat_tsum _) (Or.inr ENNReal.ofReal_ne_top)
              obtain ⟨n, hn⟩ := ((tendsto_order.1 htd).1 _ hlt).exists
              have hfs : ∑ k ∈ Finset.range n, z (((k + 2 : ℕ) : ℝ) * δ) ≠ ∞ :=
                (ENNReal.sum_lt_top.2 fun k _ => lt_of_le_of_lt (hz1 _) ENNReal.one_lt_top).ne
              have hr : N ≤ δ * (∑ k ∈ Finset.range n, z (((k + 2 : ℕ) : ℝ) * δ)).toReal + 2 * δ := by
                have hne : ENNReal.ofReal δ * ∑ k ∈ Finset.range n, z (((k + 2 : ℕ) : ℝ) * δ) ≠ ∞ :=
                  ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfs
                have := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hne, ENNReal.ofReal_ne_top⟩) hn.le
                rw [ENNReal.toReal_add hne ENNReal.ofReal_ne_top, ENNReal.toReal_mul,
                  ENNReal.toReal_ofReal hδ.le, ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ N),
                  ENNReal.toReal_ofReal (by positivity : (0:ℝ) ≤ 2 * δ)] at this
                exact this
              let c : ℕ → ℝ≥0∞ := fun k => if k < n then z (((k + 2 : ℕ) : ℝ) * δ) else 0
              have hc : ∑' k, c k = ∑ k ∈ Finset.range n, z (((k + 2 : ℕ) : ℝ) * δ) := by
                rw [tsum_eq_sum (s := Finset.range n) (fun k hk => by
                  simp only [c]; rw [if_neg]; simpa using hk)]
                refine Finset.sum_congr rfl fun k hk => ?_
                simp only [c]; rw [if_pos (by simpa using hk)]
              have ht := tann c (fun k => δ + k * δ) (by rw [hc]; exact hfs)
              have hev := (tendsto_order.1 ht).1 (-ε) (by linarith)
              filter_upwards [hev] with t ht'
              have hple := (hsand z p hzm hpm hza hz0 hp0 hp1 heq t).2
              have hle2 : ∑' k, c k * ENNReal.ofReal (σ (t - (δ + k * δ))) ≤ p t := by
                refine le_trans (ENNReal.tsum_le_tsum fun k => ?_) hple
                rw [sub_sub]
                refine mul_le_mul_left ?_ _
                simp only [c]; split_ifs
                · exact le_rfl
                · simp
              have h1 := ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (hp1 t)) hle2
              rw [hc] at ht'
              have h2 : (N - 2 * δ) * (σ t / δ) ≤
                  (∑ k ∈ Finset.range n, z (((k + 2 : ℕ) : ℝ) * δ)).toReal * σ t := by
                rw [mul_div_assoc', div_le_iff₀ hδ]
                linarith only [mul_le_mul_of_nonneg_right hr (hσ0 t)]
              linarith only [h1, h2, ht']
          -- the function `w`
          obtain ⟨c, hc, hFc⟩ := hpos
          let w : ℝ → ℝ≥0∞ := fun t => if t < 0 then 0 else F (Set.Ioi t)
          let pw : ℝ → ℝ≥0∞ := fun t => if t < 0 then 0 else 1
          have hwanti : Antitone fun t : ℝ => F (Set.Ioi t) := fun a b hab =>
            measure_mono (Set.Ioi_subset_Ioi hab)
          have hwm : Measurable w := Measurable.ite measurableSet_Iio measurable_const hwanti.measurable
          have hpwm : Measurable pw := Measurable.ite measurableSet_Iio measurable_const measurable_const
          have hwint : ∫⁻ t in Set.Ioi 0, w t = m := by
            have hlc := lintegral_eq_lintegral_meas_lt F (f := fun r : ℝ => r) hae0 measurable_id.aemeasurable
            rw [hm, hlc]
            refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
            simp only [w, if_neg (not_lt.2 (le_of_lt (Set.mem_Ioi.1 ht)))]
            rfl
          have hweq : ∀ t, pw t = w t + ∫⁻ r, pw (t - r) ∂F := by
            intro t
            have h1 : ∫⁻ r, pw (t - r) ∂F = F (Set.Iic t) := by
              rw [← lintegral_indicator_one measurableSet_Iic]
              refine lintegral_congr fun r => ?_
              simp only [pw, Set.indicator, Set.mem_Iic, Pi.one_apply]
              by_cases hrt : r ≤ t
              · rw [if_neg (by linarith), if_pos hrt]
              · rw [if_pos (by linarith), if_neg hrt]
            rw [h1]
            simp only [w, pw]
            by_cases ht : t < 0
            · rw [if_pos ht, if_pos ht, zero_add]
              refine (measure_mono_null (fun x hx => ?_) hF0).symm
              exact lt_of_le_of_lt hx ht
            · rw [if_neg ht, if_neg ht]
              have := measure_add_measure_compl (μ := F) (measurableSet_Ioi (a := t))
              rw [Set.compl_Ioi, measure_univ] at this
              exact this.symm
          have hwa : AntitoneOn w (Set.Ici 0) := by
            intro a ha b hb hab
            simp only [w, if_neg (not_lt.2 (Set.mem_Ici.1 ha)), if_neg (not_lt.2 (Set.mem_Ici.1 hb))]
            exact hwanti hab
          have hw0 : ∀ t, t < 0 → w t = 0 := fun t ht => if_pos ht
          have hpw0 : ∀ t, t < 0 → pw t = 0 := fun t ht => if_pos ht
          have hpw1 : ∀ t, pw t ≤ 1 := fun t => by simp only [pw]; split_ifs <;> simp
          have hpwr : ∀ t, 0 ≤ t → (pw t).toReal = 1 := fun t ht => by
            simp only [pw, if_neg (not_lt.2 ht)]; simp
          have hm0 : m ≠ 0 := by
            intro h0
            have h1 := (lintegral_eq_zero_iff (μ := F) ENNReal.measurable_ofReal).1 (hm ▸ h0)
            apply hFc
            refine measure_mono_null (fun r hr => ?_) (ae_iff.1 h1)
            simp only [Set.mem_ofPred_eq, Pi.zero_apply, ENNReal.ofReal_eq_zero, not_le]
            exact hc.trans hr
          set I : ℝ≥0∞ := ∫⁻ t in Set.Ioi 0, z t with hI
          have hgood : ∀ δ, δ ≤ c → F (Set.Ioi δ) ≠ 0 := fun δ hδc h0 =>
            hFc (measure_mono_null (Set.Ioi_subset_Ioi hδc) h0)
          have hx : Tendsto (fun t => (p t).toReal) atTop (𝓝 (I / m).toReal) := by
            by_cases hmtop : m = ∞
            · rw [hmtop, ENNReal.div_top, ENNReal.toReal_zero]
              obtain ⟨s, hs0, hs⟩ := gen c hc hFc
              have hzp := (hs z p hzm hpm hza hz0 hp0 hp1 heq).1 hzint
              have hwp := (hs w pw hwm hpwm hwa hw0 hpw0 hpw1 hweq).2
              rw [hwint, hmtop] at hwp
              refine tendsto_order.2 ⟨fun a ha => Eventually.of_forall fun t =>
                lt_of_lt_of_le ha ENNReal.toReal_nonneg, fun ε hε => ?_⟩
              have hA : 0 ≤ I.toReal + 2 * c := by have := ENNReal.toReal_nonneg (a := I); linarith only [this, hc]
              -- choose N with N - 2c = M, M * ε = 4 * (A + 1)
              set A := I.toReal + 2 * c with hAdef
              have h1 := hzp (ε / 2) (by linarith)
              have h2 := hwp (4 * (A + 1) / ε + 2 * c) (fun _ => ENNReal.ofReal_lt_top) 1 one_pos
              filter_upwards [h1, h2, eventually_ge_atTop (0:ℝ)] with t h1 h2 ht
              rw [hpwr t ht] at h2
              have h3 : 4 * (A + 1) / ε * s t ≤ 2 := by linarith only [h2]
              have h4 : 4 * (A + 1) * s t ≤ 2 * ε := by
                rw [div_mul_eq_mul_div, div_le_iff₀ hε] at h3
                exact h3
              by_cases hst : s t = 0
              · rw [hst] at h1; linarith only [h1, hε]
              · have : 0 < s t := lt_of_le_of_ne (hs0 t) (Ne.symm hst)
                linarith only [this, h1, h4]
            · set mr := m.toReal with hmr
              have hmr0 : 0 < mr := ENNReal.toReal_pos hm0 hmtop
              set J := I.toReal with hJ
              have hJ0 : 0 ≤ J := ENNReal.toReal_nonneg
              rw [ENNReal.toReal_div]
              suffices hsuff : Tendsto (fun t => mr * (p t).toReal) atTop (𝓝 J) by
                have := hsuff.div_const mr
                refine this.congr fun t => ?_
                field_simp
              rw [Metric.tendsto_atTop']
              suffices hh : ∀ ε > 0, ∀ᶠ t in atTop, |mr * (p t).toReal - J| < ε by
                intro ε hε
                obtain ⟨a, ha⟩ := (eventually_atTop.1 (hh ε hε))
                exact ⟨a, fun n hn => by rw [Real.dist_eq]; exact ha n hn.le⟩
              intro ε hε
              -- choose δ
              obtain ⟨δ, hδ0, hδc, hδm, hδε⟩ : ∃ δ : ℝ, 0 < δ ∧ δ ≤ c ∧ 6 * δ ≤ mr ∧
                  δ * (16 * (J + mr) / mr * 3) ≤ ε / 2 := by
                have hK : 0 < 16 * (J + mr) / mr * 3 := by positivity
                refine ⟨min c (min (mr / 6) (ε / 2 / (16 * (J + mr) / mr * 3))), ?_, min_le_left _ _, ?_, ?_⟩
                · refine lt_min hc (lt_min (by positivity) (by positivity))
                · have : min c (min (mr / 6) (ε / 2 / (16 * (J + mr) / mr * 3))) ≤ mr / 6 :=
                    (min_le_right _ _).trans (min_le_left _ _)
                  linarith only [this]
                · rw [← le_div_iff₀ hK]
                  exact (min_le_right _ _).trans (min_le_right _ _)
              obtain ⟨s, hs0, hs⟩ := gen δ hδ0 (hgood δ hδc)
              have hz1 := (hs z p hzm hpm hza hz0 hp0 hp1 heq).1 hzint
              have hz2 := (hs z p hzm hpm hza hz0 hp0 hp1 heq).2 (J - δ) (by
                intro hpos
                rw [← hI, ← ENNReal.ofReal_toReal hzint.ne]
                exact (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hpos, hδ0])).2 (by linarith only [hδ0]))
              have hw1 := (hs w pw hwm hpwm hwa hw0 hpw0 hpw1 hweq).1
                (by rw [hwint]; exact lt_top_iff_ne_top.2 hmtop)
              have hw2 := (hs w pw hwm hpwm hwa hw0 hpw0 hpw1 hweq).2 (mr - δ) (by
                intro hpos
                rw [hwint, ← ENNReal.ofReal_toReal hmtop]
                exact (ENNReal.ofReal_lt_ofReal_iff (by linarith only [hpos, hδ0])).2 (by linarith only [hδ0]))
              rw [hwint] at hw1
              rw [← hI] at hz1
              obtain ⟨η, hη0, hη1, hη2⟩ : ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ η * (J + mr) < ε / 2 := by
                have hK : 0 < J + mr := by positivity
                refine ⟨min 1 (ε / 4 / (J + mr)), lt_min one_pos (by positivity), min_le_left _ _, ?_⟩
                have : min 1 (ε / 4 / (J + mr)) ≤ ε / 4 / (J + mr) := min_le_right _ _
                rw [le_div_iff₀ hK] at this
                linarith only [this, hε]
              filter_upwards [hz1 η hη0, hz2 η hη0, hw1 η hη0, hw2 η hη0, eventually_ge_atTop (0:ℝ)]
                with t h1 h2 h3 h4 ht
              rw [hpwr t ht] at h3 h4
              set x := (p t).toReal
              set y := s t
              have hy0 : 0 ≤ y := hs0 t
              -- y ≤ 4 / mr
              have hy : mr * y ≤ 4 := by linarith only [h4, hη1, hmr0, mul_le_mul_of_nonneg_right hδm hy0]
              have hy' : y ≤ 4 / mr := by rw [le_div_iff₀ hmr0]; linarith only [hy]
              have hb : 3 * δ * y * (J + mr) ≤ ε / 2 := by
                have e1 : 3 * δ * y * (J + mr) ≤ 3 * δ * (4 / mr) * (J + mr) := by
                  have : 0 ≤ J + mr := by positivity
                  gcongr
                have e2 : 3 * δ * (4 / mr) * (J + mr) ≤ δ * (16 * (J + mr) / mr * 3) := by
                  have : 3 * δ * (4 / mr) * (J + mr) = δ * (12 * (J + mr) / mr) := by field_simp; ring
                  rw [this]
                  have hq : 0 ≤ (J + mr) / mr := by positivity
                  have : 16 * (J + mr) / mr * 3 = 48 * ((J + mr) / mr) := by ring
                  rw [this]
                  have : 12 * (J + mr) / mr = 12 * ((J + mr) / mr) := by ring
                  rw [this]
                  linarith only [mul_nonneg hδ0.le hq]
                linarith only [e1, e2, hδε]
              rw [abs_lt]
              constructor
              · -- mr x ≥ mr (J - 3δ) y - mr η ; mr y ≥ 1 - η - 2 δ y
                have f1 : mr * ((J - δ - 2 * δ) * y) ≤ mr * (x + η) := mul_le_mul_of_nonneg_left h2 hmr0.le
                have f2 : J * 1 ≤ J * ((mr + 2 * δ) * y + η) := mul_le_mul_of_nonneg_left h3 hJ0
                linarith only [f1, f2, hb, hη2, mul_nonneg (mul_nonneg hδ0.le hy0) hJ0, mul_nonneg (mul_nonneg hδ0.le hy0) hmr0.le]
              · have f1 : mr * x ≤ mr * ((J + 2 * δ) * y + η) := mul_le_mul_of_nonneg_left h1 hmr0.le
                have f2 : J * ((mr - δ - 2 * δ) * y) ≤ J * (1 + η) := mul_le_mul_of_nonneg_left h4 hJ0
                linarith only [f1, f2, hb, hη2, mul_nonneg (mul_nonneg hδ0.le hy0) hJ0, mul_nonneg (mul_nonneg hδ0.le hy0) hmr0.le]
          have hfinI : I / m ≠ ∞ := ENNReal.div_ne_top hzint.ne hm0
          have h := ENNReal.tendsto_ofReal hx
          rw [ENNReal.ofReal_toReal hfinI] at h
          refine h.congr fun t => ?_
          exact ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (hp1 t))
        intro F _ hF0 hnl z p hzm hpm hza hz0 hp0 hp1 heq hzint
        refine K3 F hF0 ?_ ?_ z p hzm hpm hza hz0 hp0 hp1 heq hzint
        · by_contra hcon
          push Not at hcon
          apply hnl 1 one_pos
          have h1 : F (Set.Ioi 0) = 0 := by
            have hU : Set.Ioi (0:ℝ) = ⋃ n : ℕ, Set.Ioi (1 / ((n:ℝ) + 1)) := by
              ext x
              simp only [Set.mem_Ioi, Set.mem_iUnion]
              constructor
              · intro hx; exact exists_nat_one_div_lt hx
              · rintro ⟨n, hn⟩
                exact lt_trans (by positivity) hn
            rw [hU]
            exact measure_iUnion_null fun n => hcon _ (by positivity)
          have h2 : ∀ᵐ r ∂F, ¬ r < 0 := measure_eq_zero_iff_ae_notMem.1 hF0
          have h3 : ∀ᵐ r ∂F, ¬ 0 < r := measure_eq_zero_iff_ae_notMem.1 h1
          filter_upwards [h2, h3] with r h2 h3
          exact ⟨0, by simp; linarith⟩
        · intro δ hδ hFδ
          obtain ⟨σ, B, L, hσ0, hσB, hσL, hσn, hσe, hσs⟩ := K2 F hF0 δ hδ hFδ
          exact ⟨σ, B, hσ0, hσB, K1 F hF0 hnl σ B L δ hδ hσ0 hσB hσL hσn hσe, hσs⟩
      have hR12 : ∀ α : PMF S, (∃ E : Sample S → ℝ, Measurable E ∧ (∀ ω, 0 ≤ E ω) ∧
          ∀ t : ℝ, occupation M α μ t =
            ∫⁻ ω in {ω | ∃ n : ℕ, state ω n = μ}, occupation M (PMF.pure μ) μ (t - E ω) ∂law M α) ∧
        (∃ R : Sample S → ℝ, Measurable R ∧ (∀ ω, 0 ≤ R ω) ∧
          (∀ ω, (∃ n : ℕ, 0 < n ∧ state ω n = μ) → returnTime μ ω = ENNReal.ofReal (R ω)) ∧
          ∀ t : ℝ, occupation M (PMF.pure μ) μ t =
            (if t < 0 then 0 else law M (PMF.pure μ) {ω | t < lifetime 0 ω}) +
            ∫⁻ ω in {ω | ∃ n : ℕ, 0 < n ∧ state ω n = μ},
              occupation M (PMF.pure μ) μ (t - R ω) ∂law M (PMF.pure μ)) := by
        clear hKRT h_mean h_nonperiodic α
        intro α
        have hwp : ∀ i j, IsProbabilityMeasure (M.wait i j) := M.wait_probability
        -- Measurability of the constructed path.
        have hstate : ∀ n : ℕ, Measurable (fun ω : Sample S => state ω n) := by
          intro n
          induction n with
          | zero => exact measurable_fst
          | succ n ih =>
            refine measurable_to_countable' fun j => ?_
            have : (fun ω : Sample S => state ω (n + 1)) ⁻¹' {j} =
                ⋃ i : S, ((fun ω : Sample S => state ω n) ⁻¹' {i}) ∩
                  {ω : Sample S | ω.2.1 (n, i) = j} := by
              ext ω; simp [state]
            rw [this]
            refine MeasurableSet.iUnion fun i => (ih (measurableSet_singleton i)).inter ?_
            have hm : Measurable (fun ω : Sample S => ω.2.1 (n, i)) :=
              (measurable_pi_apply (n, i)).comp (measurable_fst.comp measurable_snd)
            exact hm (measurableSet_singleton j)
        have hlife : ∀ n : ℕ, Measurable (lifetime n : Sample S → ℝ) := by
          intro n
          have h2 : Measurable (fun ω : Sample S => (state ω n, state ω (n + 1))) :=
            (hstate n).prodMk (hstate (n + 1))
          let g : (ℕ × S × S → ℝ≥0) × (S × S) → ℝ := fun p => ((p.1 (n, p.2.1, p.2.2) : ℝ≥0) : ℝ)
          have hg : Measurable g := by
            refine measurable_coe_nnreal_real.comp ?_
            refine measurable_from_prod_countable_left fun ij => ?_
            exact measurable_pi_apply (n, ij.1, ij.2)
          have hf : Measurable (fun ω : Sample S => (ω.2.2, (state ω n, state ω (n + 1)))) :=
            (measurable_snd.comp measurable_snd).prodMk h2
          exact hg.comp hf
        have hepoch : ∀ n : ℕ, Measurable (epoch n : Sample S → ℝ) := by
          intro n
          unfold epoch
          exact Finset.measurable_sum _ fun k _ => hlife k
        have hocc : ∀ t : ℝ, MeasurableSet {ω : Sample S | Occupies μ t ω} := by
          intro t
          have : {ω : Sample S | Occupies μ t ω} = ⋃ n : ℕ,
              ((fun ω : Sample S => state ω n) ⁻¹' {μ}) ∩ {ω | epoch n ω ≤ t} ∩
                {ω | t < epoch (n + 1) ω} := by
            ext ω; simp [Occupies, and_assoc]
          rw [this]
          exact MeasurableSet.iUnion fun n =>
            ((hstate n (measurableSet_singleton μ)).inter (measurableSet_le (hepoch n) measurable_const)).inter
              (measurableSet_lt measurable_const (hepoch (n + 1)))
        have hg1 : ∀ n : ℕ, MeasurePreserving
            (fun p : (ℕ × S → S) × (ℕ × S → S) => fun k : ℕ × S =>
              if k.1 < n then p.1 k else p.2 (k.1 - n, k.2)) ((Measure.infinitePi (fun k : ℕ × S => (M.transition k.2).toMeasure)).prod (Measure.infinitePi (fun k : ℕ × S => (M.transition k.2).toMeasure))) (Measure.infinitePi (fun k : ℕ × S => (M.transition k.2).toMeasure)) := by
          intro n
          classical
          have hmeas : Measurable (fun p : (ℕ × S → S) × (ℕ × S → S) => fun k : ℕ × S =>
              if k.1 < n then p.1 k else p.2 (k.1 - n, k.2)) := by
            refine measurable_pi_lambda _ fun k => ?_
            by_cases hk : k.1 < n
            · simp only [hk, if_true]
              exact (measurable_pi_apply k).comp measurable_fst
            · simp only [hk, if_false]
              exact (measurable_pi_apply (k.1 - n, k.2)).comp measurable_snd
          refine ⟨hmeas, ?_⟩
          refine Measure.eq_infinitePi _ fun s t ht => ?_
          rw [Measure.map_apply hmeas (.pi s.countable_toSet fun _ _ => ht _)]
          have hpre : (fun p : (ℕ × S → S) × (ℕ × S → S) => fun k : ℕ × S =>
              if k.1 < n then p.1 k else p.2 (k.1 - n, k.2)) ⁻¹' (Set.pi (s : Set (ℕ × S)) t) =
              (Set.pi (s.filter (fun k => k.1 < n) : Finset (ℕ × S)) t) ×ˢ
              (Set.pi ((s.filter (fun k => ¬ k.1 < n)).image (fun k => (k.1 - n, k.2)) : Finset (ℕ × S))
                (fun k => t (k.1 + n, k.2))) := by
            ext p
            simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_filter,
              Finset.mem_image]
            constructor
            · intro h
              refine ⟨fun k hk => ?_, ?_⟩
              · have := h k hk.1
                simpa [hk.2] using this
              · rintro k ⟨k', ⟨hk', hk'n⟩, rfl⟩
                have := h k' hk'
                have e : ((k'.1 - n + n, k'.2) : ℕ × S) = k' := by
                  refine Prod.ext (Nat.sub_add_cancel (by omega)) rfl
                simp only [hk'n, if_false] at this
                simpa only [e] using this
            · rintro ⟨h1, h2⟩ k hk
              by_cases hkn : k.1 < n
              · simpa [hkn] using h1 k ⟨hk, hkn⟩
              · have := h2 (k.1 - n, k.2) ⟨k, ⟨hk, hkn⟩, rfl⟩
                have e : ((k.1 - n + n, k.2) : ℕ × S) = k := by
                  refine Prod.ext (Nat.sub_add_cancel (by omega)) rfl
                simp only [hkn, if_false]
                simpa only [e] using this
          rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht i),
            Measure.infinitePi_pi _ (fun i _ => ht _), Finset.prod_image, ← Finset.prod_filter_mul_prod_filter_not s (fun k => k.1 < n)]
          · congr 1
            refine Finset.prod_congr rfl fun k hk => ?_
            have hkn := (Finset.mem_filter.1 hk).2
            have e : ((k.1 - n + n, k.2) : ℕ × S) = k := by
              refine Prod.ext (Nat.sub_add_cancel (by omega)) rfl
            simp only [e]
          · intro x hx y hy hxy
            have hx' := (Finset.mem_filter.1 hx).2
            have hy' := (Finset.mem_filter.1 hy).2
            simp only [Prod.mk.injEq] at hxy
            refine Prod.ext (by omega) hxy.2
        have hg2 : ∀ n : ℕ, MeasurePreserving
            (fun p : (ℕ × (S × S) → ℝ≥0) × (ℕ × (S × S) → ℝ≥0) => fun k : ℕ × (S × S) =>
              if k.1 < n then p.1 k else p.2 (k.1 - n, k.2)) ((Measure.infinitePi (fun k : ℕ × S × S => M.wait k.2.1 k.2.2)).prod (Measure.infinitePi (fun k : ℕ × S × S => M.wait k.2.1 k.2.2))) (Measure.infinitePi (fun k : ℕ × S × S => M.wait k.2.1 k.2.2)) := by
          intro n
          classical
          have hmeas : Measurable (fun p : (ℕ × (S × S) → ℝ≥0) × (ℕ × (S × S) → ℝ≥0) => fun k : ℕ × (S × S) =>
              if k.1 < n then p.1 k else p.2 (k.1 - n, k.2)) := by
            refine measurable_pi_lambda _ fun k => ?_
            by_cases hk : k.1 < n
            · simp only [hk, if_true]
              exact (measurable_pi_apply k).comp measurable_fst
            · simp only [hk, if_false]
              exact (measurable_pi_apply (k.1 - n, k.2)).comp measurable_snd
          refine ⟨hmeas, ?_⟩
          refine Measure.eq_infinitePi _ fun s t ht => ?_
          rw [Measure.map_apply hmeas (.pi s.countable_toSet fun _ _ => ht _)]
          have hpre : (fun p : (ℕ × (S × S) → ℝ≥0) × (ℕ × (S × S) → ℝ≥0) => fun k : ℕ × (S × S) =>
              if k.1 < n then p.1 k else p.2 (k.1 - n, k.2)) ⁻¹' (Set.pi (s : Set (ℕ × (S × S))) t) =
              (Set.pi (s.filter (fun k => k.1 < n) : Finset (ℕ × (S × S))) t) ×ˢ
              (Set.pi ((s.filter (fun k => ¬ k.1 < n)).image (fun k => (k.1 - n, k.2)) : Finset (ℕ × (S × S)))
                (fun k => t (k.1 + n, k.2))) := by
            ext p
            simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Set.mem_prod, Finset.mem_filter,
              Finset.mem_image]
            constructor
            · intro h
              refine ⟨fun k hk => ?_, ?_⟩
              · have := h k hk.1
                simpa [hk.2] using this
              · rintro k ⟨k', ⟨hk', hk'n⟩, rfl⟩
                have := h k' hk'
                have e : ((k'.1 - n + n, k'.2) : ℕ × (S × S)) = k' := by
                  refine Prod.ext (Nat.sub_add_cancel (by omega)) rfl
                simp only [hk'n, if_false] at this
                simpa only [e] using this
            · rintro ⟨h1, h2⟩ k hk
              by_cases hkn : k.1 < n
              · simpa [hkn] using h1 k ⟨hk, hkn⟩
              · have := h2 (k.1 - n, k.2) ⟨k, ⟨hk, hkn⟩, rfl⟩
                have e : ((k.1 - n + n, k.2) : ℕ × (S × S)) = k := by
                  refine Prod.ext (Nat.sub_add_cancel (by omega)) rfl
                simp only [hkn, if_false]
                simpa only [e] using this
          rw [hpre, Measure.prod_prod, Measure.infinitePi_pi _ (fun i _ => ht i),
            Measure.infinitePi_pi _ (fun i _ => ht _), Finset.prod_image, ← Finset.prod_filter_mul_prod_filter_not s (fun k => k.1 < n)]
          · congr 1
            refine Finset.prod_congr rfl fun k hk => ?_
            have hkn := (Finset.mem_filter.1 hk).2
            have e : ((k.1 - n + n, k.2) : ℕ × (S × S)) = k := by
              refine Prod.ext (Nat.sub_add_cancel (by omega)) rfl
            simp only [e]
          · intro x hx y hy hxy
            have hx' := (Finset.mem_filter.1 hx).2
            have hy' := (Finset.mem_filter.1 hy).2
            simp only [Prod.mk.injEq] at hxy
            refine Prod.ext (by omega) hxy.2
        set T1 : Measure (ℕ × S → S) := Measure.infinitePi (fun k : ℕ × S => (M.transition k.2).toMeasure) with hT1
        set T2 : Measure (ℕ × S × S → ℝ≥0) := Measure.infinitePi (fun k : ℕ × S × S => M.wait k.2.1 k.2.2) with hT2
        let gl1 : ℕ → (ℕ × S → S) → (ℕ × S → S) → (ℕ × S → S) := fun n a b k =>
          if k.1 < n then a k else b (k.1 - n, k.2)
        let gl2 : ℕ → (ℕ × S × S → ℝ≥0) → (ℕ × S × S → ℝ≥0) → (ℕ × S × S → ℝ≥0) := fun n a b k =>
          if k.1 < n then a k else b (k.1 - n, k.2)
        let G : ℕ → Sample S → ((ℕ × S → S) × (ℕ × S × S → ℝ≥0)) → Sample S := fun n ω x =>
          (ω.1, gl1 n ω.2.1 x.1, gl2 n ω.2.2 x.2)
        -- path identities
        have hst1 : ∀ n ω x, ∀ k, k ≤ n → state (G n ω x) k = state ω k := by
          intro n ω x k
          induction k with
          | zero => intro _; rfl
          | succ k ih =>
            intro hk
            have := ih (by omega)
            simp only [state]
            rw [this]
            simp only [G, gl1]
            rw [if_pos (by simpa using (by omega : k < n))]
        have hst2 : ∀ n ω x, ∀ k, state (G n ω x) (n + k) = state (state ω n, x) k := by
          intro n ω x k
          induction k with
          | zero => simp only [Nat.add_zero, state]; exact hst1 n ω x n le_rfl
          | succ k ih =>
            rw [← Nat.add_assoc]
            simp only [state]
            rw [ih]
            simp only [G, gl1]
            rw [if_neg (by simp)]
            simp
        have hlf1 : ∀ n ω x, ∀ k, k < n → lifetime k (G n ω x) = lifetime k ω := by
          intro n ω x k hk
          simp only [lifetime]
          rw [hst1 n ω x k hk.le, hst1 n ω x (k+1) hk]
          simp only [G, gl2]
          rw [if_pos (by simpa using hk)]
        have hlf2 : ∀ n ω x, ∀ k, lifetime (n + k) (G n ω x) = lifetime k (state ω n, x) := by
          intro n ω x k
          simp only [lifetime]
          rw [Nat.add_assoc, hst2 n ω x k, hst2 n ω x (k+1)]
          simp only [G, gl2]
          rw [if_neg (by simp)]
          simp
        have hep : ∀ n ω x, ∀ k, epoch (n + k) (G n ω x) = epoch n ω + epoch k (state ω n, x) := by
          intro n ω x k
          simp only [epoch]
          rw [Finset.sum_range_add]
          congr 1
          · exact Finset.sum_congr rfl fun i hi => hlf1 n ω x i (Finset.mem_range.1 hi)
          · exact Finset.sum_congr rfl fun i _ => hlf2 n ω x i
        -- measure identity
        have hlaw : ∀ (β : PMF S) (n : ℕ) (B : Set (Sample S)), MeasurableSet B →
            law M β B = ∫⁻ ω, (T1.prod T2) {x | G n ω x ∈ B} ∂law M β := by
          intro β n B hB
          have hP1 : IsProbabilityMeasure T1 := by rw [hT1]; infer_instance
          have hP2 : IsProbabilityMeasure T2 := by rw [hT2]; infer_instance
          have hGm : Measurable (fun p : Sample S × ((ℕ × S → S) × (ℕ × S × S → ℝ≥0)) => G n p.1 p.2) := by
            refine (measurable_fst.comp measurable_fst).prodMk (Measurable.prodMk ?_ ?_)
            · exact (hg1 n).measurable.comp
                (((measurable_fst.comp (measurable_snd.comp measurable_fst))).prodMk (measurable_fst.comp measurable_snd))
            · exact (hg2 n).measurable.comp
                (((measurable_snd.comp (measurable_snd.comp measurable_fst))).prodMk (measurable_snd.comp measurable_snd))
          let φ : Sample S → ℝ≥0∞ := B.indicator 1
          have hφ : Measurable φ := measurable_one.indicator hB
          have hLHS : law M β B = ∫⁻ i, ∫⁻ x, ∫⁻ y, φ (i, x, y) ∂T2 ∂T1 ∂β.toMeasure := by
            rw [← lintegral_indicator_one hB]
            show ∫⁻ ω, φ ω ∂(β.toMeasure.prod (T1.prod T2)) = _
            rw [lintegral_prod _ hφ.aemeasurable]
            refine lintegral_congr fun i => ?_
            exact lintegral_prod (fun y => φ (i, y)) (hφ.comp measurable_prodMk_left).aemeasurable
          have hRHS : ∫⁻ ω, (T1.prod T2) {x | G n ω x ∈ B} ∂law M β =
              ∫⁻ i, ∫⁻ a, ∫⁻ c, ∫⁻ b, ∫⁻ d, φ (G n (i, a, c) (b, d)) ∂T2 ∂T1 ∂T2 ∂T1 ∂β.toMeasure := by
            have h1 : ∀ ω, (T1.prod T2) {x | G n ω x ∈ B} = ∫⁻ b, ∫⁻ d, φ (G n ω (b, d)) ∂T2 ∂T1 := by
              intro ω
              have hm : Measurable (fun x => G n ω x) := hGm.comp measurable_prodMk_left
              have h0 : MeasurableSet {x | G n ω x ∈ B} := hm hB
              rw [← lintegral_indicator_one h0]
              exact lintegral_prod (fun x => φ (G n ω x)) (hφ.comp hm).aemeasurable
            have h2 : Measurable (fun ω => ∫⁻ b, ∫⁻ d, φ (G n ω (b, d)) ∂T2 ∂T1) := by
              refine Measurable.lintegral_prod_right' (f := fun p : Sample S × (ℕ × S → S) => ∫⁻ d, φ (G n p.1 (p.2, d)) ∂T2) ?_
              refine Measurable.lintegral_prod_right' (f := fun p : (Sample S × (ℕ × S → S)) × (ℕ × S × S → ℝ≥0) => φ (G n p.1.1 (p.1.2, p.2))) ?_
              exact hφ.comp (hGm.comp ((measurable_fst.comp measurable_fst).prodMk ((measurable_snd.comp measurable_fst).prodMk measurable_snd)))
            simp_rw [h1]
            show ∫⁻ ω, _ ∂(β.toMeasure.prod (T1.prod T2)) = _
            rw [lintegral_prod _ h2.aemeasurable]
            refine lintegral_congr fun i => ?_
            exact lintegral_prod (fun y => ∫⁻ b, ∫⁻ d, φ (G n (i, y) (b, d)) ∂T2 ∂T1) (h2.comp measurable_prodMk_left).aemeasurable
          rw [hLHS, hRHS]
          refine lintegral_congr fun i => ?_
          have hx : Measurable (fun x => ∫⁻ y, φ (i, x, y) ∂T2) := by
            refine Measurable.lintegral_prod_right' (f := fun p : (ℕ × S → S) × (ℕ × S × S → ℝ≥0) => φ (i, p.1, p.2)) ?_
            exact hφ.comp measurable_prodMk_left
          rw [← (hg1 n).lintegral_comp hx]
          refine (lintegral_prod _ (hx.comp (hg1 n).measurable).aemeasurable).trans ?_
          refine lintegral_congr fun a => ?_
          have hy : ∀ b, ∫⁻ y, φ (i, gl1 n a b, y) ∂T2 = ∫⁻ c, ∫⁻ d, φ (i, gl1 n a b, gl2 n c d) ∂T2 ∂T2 := by
            intro b
            have hm : Measurable (fun y => φ (i, gl1 n a b, y)) :=
              hφ.comp (measurable_prodMk_left.comp measurable_prodMk_left)
            rw [← (hg2 n).lintegral_comp hm]
            exact lintegral_prod _ (hm.comp (hg2 n).measurable).aemeasurable
          refine (lintegral_congr hy).trans ?_
          rw [lintegral_lintegral_swap]
          refine Measurable.aemeasurable ?_
          refine Measurable.lintegral_prod_right' (f := fun p : ((ℕ × S → S) × (ℕ × S × S → ℝ≥0)) × (ℕ × S × S → ℝ≥0) => φ (i, gl1 n a p.1.1, gl2 n p.1.2 p.2)) ?_
          refine hφ.comp (measurable_const.prodMk (Measurable.prodMk ?_ ?_))
          · exact (hg1 n).measurable.comp (measurable_const.prodMk (measurable_fst.comp measurable_fst))
          · exact (hg2 n).measurable.comp ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
        have hpure : ∀ C : Set (Sample S), MeasurableSet C →
            law M (PMF.pure μ) C = (T1.prod T2) {x | (μ, x) ∈ C} := by
          intro C hC
          show ((PMF.pure μ).toMeasure.prod (T1.prod T2)) C = _
          have hP1 : IsProbabilityMeasure T1 := by rw [hT1]; infer_instance
          have hP2 : IsProbabilityMeasure T2 := by rw [hT2]; infer_instance
          rw [Measure.prod_apply hC, PMF.toMeasure_pure, lintegral_dirac]
          rfl
        have hlate : ∀ (n : ℕ) (t : ℝ), MeasurableSet {ω : Sample S | ∃ m, n ≤ m ∧ state ω m = μ ∧ epoch m ω ≤ t ∧ t < epoch (m+1) ω} := by
          intro n t
          have : {ω : Sample S | ∃ m, n ≤ m ∧ state ω m = μ ∧ epoch m ω ≤ t ∧ t < epoch (m+1) ω} = ⋃ m : ℕ, ⋃ (_ : n ≤ m),
              ((fun ω : Sample S => state ω m) ⁻¹' {μ}) ∩ {ω | epoch m ω ≤ t} ∩
                {ω | t < epoch (m + 1) ω} := by
            ext ω; simp [and_assoc, and_left_comm]
          rw [this]
          exact MeasurableSet.iUnion fun m => MeasurableSet.iUnion fun _ =>
            ((hstate m (measurableSet_singleton μ)).inter (measurableSet_le (hepoch m) measurable_const)).inter
              (measurableSet_lt measurable_const (hepoch (m + 1)))
        -- strong Markov at step n
        have hmarkov : ∀ (β : PMF S) (n : ℕ) (A : Set (Sample S)), MeasurableSet A →
            (∀ ω ∈ A, state ω n = μ) → (∀ ω x, G n ω x ∈ A ↔ ω ∈ A) → ∀ t : ℝ,
            law M β (A ∩ {ω | ∃ m, n ≤ m ∧ state ω m = μ ∧ epoch m ω ≤ t ∧ t < epoch (m+1) ω}) =
              ∫⁻ ω in A, occupation M (PMF.pure μ) μ (t - epoch n ω) ∂law M β := by
          intro β n A hA hAμ hAG t
          rw [hlaw β n _ (hA.inter (hlate n t)), ← lintegral_indicator hA]
          refine lintegral_congr fun ω => ?_
          by_cases hω : ω ∈ A
          · rw [Set.indicator_of_mem hω]
            unfold occupation
            rw [hpure _ (hocc _)]
            congr 1
            ext x
            simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, hAG, hω, true_and, Occupies]
            have hs : state ω n = μ := hAμ ω hω
            constructor
            · rintro ⟨m, hm, h1, h2, h3⟩
              obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
              rw [hst2, hs] at h1
              rw [hep, hs] at h2
              rw [Nat.add_assoc, hep, hs] at h3
              exact ⟨k, h1, by linarith, by linarith⟩
            · rintro ⟨k, h1, h2, h3⟩
              refine ⟨n + k, by omega, ?_, ?_, ?_⟩
              · rw [hst2, hs]; exact h1
              · rw [hep, hs]; linarith
              · rw [Nat.add_assoc, hep, hs]; linarith
          · rw [Set.indicator_of_notMem hω]
            have : {x | G n ω x ∈ A ∩ {ω | ∃ m, n ≤ m ∧ state ω m = μ ∧ epoch m ω ≤ t ∧ t < epoch (m+1) ω}} = ∅ := by
              ext x
              simp [hAG, hω]
            rw [this, measure_empty]
        have hlnn : ∀ n (ω : Sample S), 0 ≤ lifetime n ω := fun n ω => NNReal.coe_nonneg _
        have hen : ∀ n (ω : Sample S), 0 ≤ epoch n ω := fun n ω => Finset.sum_nonneg fun k _ => hlnn k ω
        have hmono : ∀ (ω : Sample S), Monotone (fun n => epoch n ω) := by
          intro ω
          refine monotone_nat_of_le_succ fun n => ?_
          simp only [epoch, Finset.sum_range_succ]
          linarith [hlnn n ω]
        -- first entries at steps ≥ c
        have hmain : ∀ (c : ℕ) (β : PMF S), ∃ R : Sample S → ℝ, Measurable R ∧ (∀ ω, 0 ≤ R ω) ∧
            (∀ ω n, c ≤ n → state ω n = μ → (∀ m, c ≤ m → m < n → state ω m ≠ μ) → R ω = epoch n ω) ∧
            ∀ t : ℝ, law M β {ω | ∃ m, c ≤ m ∧ state ω m = μ ∧ epoch m ω ≤ t ∧ t < epoch (m+1) ω} =
              ∫⁻ ω in {ω | ∃ n, c ≤ n ∧ state ω n = μ}, occupation M (PMF.pure μ) μ (t - R ω) ∂law M β := by
          intro c β
          classical
          let A : ℕ → Set (Sample S) := fun n => {ω | c ≤ n ∧ state ω n = μ ∧ ∀ m, c ≤ m → m < n → state ω m ≠ μ}
          have hAm : ∀ n, MeasurableSet (A n) := by
            intro n
            have : A n = {ω | c ≤ n} ∩ (((fun ω : Sample S => state ω n) ⁻¹' {μ}) ∩
                ⋂ m : ℕ, ⋂ (_ : c ≤ m), ⋂ (_ : m < n), ((fun ω : Sample S => state ω m) ⁻¹' {μ})ᶜ) := by
              ext ω; simp [A]
            rw [this]
            exact (MeasurableSet.const _).inter ((hstate n (measurableSet_singleton μ)).inter
              (MeasurableSet.iInter fun m => MeasurableSet.iInter fun _ => MeasurableSet.iInter fun _ =>
                (hstate m (measurableSet_singleton μ)).compl))
          have hAd : Pairwise (Function.onFun Disjoint A) := by
            intro i j hij
            rw [Function.onFun, Set.disjoint_left]
            rintro ω ⟨h1, h2, h3⟩ ⟨h4, h5, h6⟩
            rcases lt_or_gt_of_ne hij with h | h
            · exact h6 i h1 h h2
            · exact h3 j h4 h h5
          have hAU : {ω : Sample S | ∃ n, c ≤ n ∧ state ω n = μ} = ⋃ n, A n := by
            ext ω
            simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A]
            constructor
            · intro h
              exact ⟨Nat.find h, (Nat.find_spec h).1, (Nat.find_spec h).2, fun m hm hmn hs => Nat.find_min h hmn ⟨hm, hs⟩⟩
            · rintro ⟨n, h1, h2, _⟩
              exact ⟨n, h1, h2⟩
          let R : Sample S → ℝ := fun ω => if h : ∃ n, c ≤ n ∧ state ω n = μ then epoch (Nat.find h) ω else 0
          have hRA : ∀ n, ∀ ω ∈ A n, R ω = epoch n ω := by
            rintro n ω ⟨h1, h2, h3⟩
            have h : ∃ n, c ≤ n ∧ state ω n = μ := ⟨n, h1, h2⟩
            have : Nat.find h = n := by
              rw [Nat.find_eq_iff]
              exact ⟨⟨h1, h2⟩, fun m hm hc => h3 m hc.1 hm hc.2⟩
            simp only [R, dif_pos h, this]
          have hR0 : ∀ ω, ω ∉ ⋃ n, A n → R ω = 0 := by
            intro ω hω
            rw [← hAU] at hω
            simp only [R]
            exact dif_neg hω
          have hRm : Measurable R := by
            intro B hB
            have : R ⁻¹' B = (⋃ n, A n ∩ (epoch n) ⁻¹' B) ∪ ((⋃ n, A n)ᶜ ∩ {ω | (0:ℝ) ∈ B}) := by
              ext ω
              simp only [Set.mem_preimage, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
              by_cases hω : ω ∈ ⋃ n, A n
              · obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hω
                constructor
                · intro h
                  left
                  exact Set.mem_iUnion.2 ⟨n, hn, by simpa [hRA n ω hn] using h⟩
                · rintro (h | h)
                  · obtain ⟨k, hk, hk2⟩ := Set.mem_iUnion.1 h
                    rw [hRA k ω hk]; exact hk2
                  · exact absurd hω h.1
              · rw [hR0 ω hω]
                constructor
                · intro h; right; exact ⟨hω, h⟩
                · rintro (h | h)
                  · obtain ⟨k, hk, hk2⟩ := Set.mem_iUnion.1 h
                    exact absurd (Set.mem_iUnion.2 ⟨k, hk⟩) hω
                  · exact h.2
            rw [this]
            exact (MeasurableSet.iUnion fun n => (hAm n).inter (hepoch n hB)).union
              ((MeasurableSet.iUnion hAm).compl.inter (MeasurableSet.const _))
          refine ⟨R, hRm, ?_, ?_, ?_⟩
          · intro ω
            simp only [R]
            split_ifs
            · exact hen _ _
            · exact le_rfl
          · intro ω n h1 h2 h3
            exact hRA n ω ⟨h1, h2, h3⟩
          · intro t
            have hL : {ω : Sample S | ∃ m, c ≤ m ∧ state ω m = μ ∧ epoch m ω ≤ t ∧ t < epoch (m+1) ω} =
                ⋃ n, (A n ∩ {ω | ∃ m, n ≤ m ∧ state ω m = μ ∧ epoch m ω ≤ t ∧ t < epoch (m+1) ω}) := by
              ext ω
              simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff]
              constructor
              · rintro ⟨m, h1, h2, h3⟩
                have : ω ∈ ⋃ n, A n := by rw [← hAU]; exact ⟨m, h1, h2⟩
                obtain ⟨n, hn⟩ := Set.mem_iUnion.1 this
                refine ⟨n, hn, m, ?_, h2, h3⟩
                by_contra hlt
                exact hn.2.2 m h1 (by omega) h2
              · rintro ⟨n, hn, m, hm, h⟩
                exact ⟨m, hn.1.trans hm, h⟩
            rw [hL, hAU, measure_iUnion (fun i j hij => (hAd hij).mono Set.inter_subset_left Set.inter_subset_left)
              (fun n => (hAm n).inter (hlate n t)), lintegral_iUnion hAm hAd]
            refine tsum_congr fun n => ?_
            rw [hmarkov β n (A n) (hAm n) (fun ω hω => hω.2.1) ?_ t]
            · refine setLIntegral_congr_fun (hAm n) fun ω hω => ?_
              simp only [hRA n ω hω]
            · intro ω x
              simp only [A, Set.mem_ofPred_eq]
              rw [hst1 n ω x n le_rfl]
              constructor
              · rintro ⟨h1, h2, h3⟩
                exact ⟨h1, h2, fun m hm hmn => by rw [← hst1 n ω x m hmn.le]; exact h3 m hm hmn⟩
              · rintro ⟨h1, h2, h3⟩
                exact ⟨h1, h2, fun m hm hmn => by rw [hst1 n ω x m hmn.le]; exact h3 m hm hmn⟩
        refine ⟨?_, ?_⟩
        · obtain ⟨E, h1, h2, -, h4⟩ := hmain 0 α
          refine ⟨E, h1, h2, fun t => ?_⟩
          have := h4 t
          simp only [Nat.zero_le, true_and] at this
          exact this
        · obtain ⟨R, h1, h2, h3, h4⟩ := hmain 1 (PMF.pure μ)
          refine ⟨R, h1, h2, ?_, fun t => ?_⟩
          · intro ω h
            unfold returnTime
            rw [dif_pos h]
            congr 1
            symm
            classical
            refine h3 ω _ (Nat.find_spec h).1 (Nat.find_spec h).2 fun m hm hmn hs => Nat.find_min h hmn ⟨hm, hs⟩
          · have h5 : ∫⁻ ω in {ω | ∃ n : ℕ, 0 < n ∧ state ω n = μ},
                occupation M (PMF.pure μ) μ (t - R ω) ∂law M (PMF.pure μ) =
                law M (PMF.pure μ) {ω | ∃ m, 1 ≤ m ∧ state ω m = μ ∧ epoch m ω ≤ t ∧ t < epoch (m+1) ω} := (h4 t).symm
            rw [h5]
            have hlm : MeasurableSet {ω : Sample S | state ω 0 = μ ∧ epoch 0 ω ≤ t ∧ t < epoch (0+1) ω} := by
              have : {ω : Sample S | state ω 0 = μ ∧ epoch 0 ω ≤ t ∧ t < epoch (0+1) ω} = ((fun ω : Sample S => state ω 0) ⁻¹' {μ}) ∩ ({ω | epoch 0 ω ≤ t} ∩
                {ω | t < epoch (0 + 1) ω}) := by
                ext ω; simp
              rw [this]
              exact ((hstate 0 (measurableSet_singleton μ)).inter ((measurableSet_le (hepoch 0) measurable_const).inter
                (measurableSet_lt measurable_const (hepoch (0 + 1)))))
            have hU : {ω : Sample S | Occupies μ t ω} = {ω : Sample S | state ω 0 = μ ∧ epoch 0 ω ≤ t ∧ t < epoch (0+1) ω} ∪
                {ω | ∃ m, 1 ≤ m ∧ state ω m = μ ∧ epoch m ω ≤ t ∧ t < epoch (m+1) ω} := by
              ext ω
              simp only [Occupies, Set.mem_ofPred_eq, Set.mem_union]
              constructor
              · rintro ⟨n, hn⟩
                rcases Nat.eq_zero_or_pos n with rfl | h
                · exact Or.inl hn
                · exact Or.inr ⟨n, h, hn⟩
              · rintro (h | ⟨n, -, h⟩)
                · exact ⟨0, h⟩
                · exact ⟨n, h⟩
            have hD : Disjoint {ω : Sample S | state ω 0 = μ ∧ epoch 0 ω ≤ t ∧ t < epoch (0+1) ω}
                {ω | ∃ m, 1 ≤ m ∧ state ω m = μ ∧ epoch m ω ≤ t ∧ t < epoch (m+1) ω} := by
              rw [Set.disjoint_left]
              rintro ω ⟨_, _, h⟩ ⟨m, hm, _, h', _⟩
              have := hmono ω hm
              simp only at this
              rw [Nat.zero_add] at h
              linarith
            unfold occupation
            rw [hU, measure_union hD (hlate 1 t)]
            congr 1
            rw [hpure _ hlm]
            have he0 : ∀ ω : Sample S, epoch 0 ω = 0 := fun ω => by simp [epoch]
            have he1 : ∀ ω : Sample S, epoch (0+1) ω = lifetime 0 ω := fun ω => by simp [epoch]
            simp only [he0, he1]
            have hlt : MeasurableSet {ω : Sample S | t < lifetime 0 ω} := measurableSet_lt measurable_const (hlife 0)
            split_ifs with ht
            · have : {x | ((μ, x) : Sample S) ∈ {ω : Sample S | state ω 0 = μ ∧ 0 ≤ t ∧ t < lifetime 0 ω}} = ∅ := by
                ext x
                simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
                rintro ⟨_, h, _⟩
                linarith
              rw [this, measure_empty]
            · rw [hpure _ hlt]
              congr 1
              ext x
              simp only [Set.mem_ofPred_eq]
              constructor
              · rintro ⟨_, _, h⟩; exact h
              · intro h; exact ⟨rfl, not_lt.1 ht, h⟩
      -- Measurability of the constructed path.
      have hstate : ∀ n : ℕ, Measurable (fun ω : Sample S => state ω n) := by
        intro n
        induction n with
        | zero => exact measurable_fst
        | succ n ih =>
          refine measurable_to_countable' fun j => ?_
          have : (fun ω : Sample S => state ω (n + 1)) ⁻¹' {j} =
              ⋃ i : S, ((fun ω : Sample S => state ω n) ⁻¹' {i}) ∩
                {ω : Sample S | ω.2.1 (n, i) = j} := by
            ext ω; simp [state]
          rw [this]
          refine MeasurableSet.iUnion fun i => (ih (measurableSet_singleton i)).inter ?_
          have hm : Measurable (fun ω : Sample S => ω.2.1 (n, i)) :=
            (measurable_pi_apply (n, i)).comp (measurable_fst.comp measurable_snd)
          exact hm (measurableSet_singleton j)
      have hlife : ∀ n : ℕ, Measurable (lifetime n : Sample S → ℝ) := by
        intro n
        have h2 : Measurable (fun ω : Sample S => (state ω n, state ω (n + 1))) :=
          (hstate n).prodMk (hstate (n + 1))
        let g : (ℕ × S × S → ℝ≥0) × (S × S) → ℝ := fun p => ((p.1 (n, p.2.1, p.2.2) : ℝ≥0) : ℝ)
        have hg : Measurable g := by
          refine measurable_coe_nnreal_real.comp ?_
          refine measurable_from_prod_countable_left fun ij => ?_
          exact measurable_pi_apply (n, ij.1, ij.2)
        have hf : Measurable (fun ω : Sample S => (ω.2.2, (state ω n, state ω (n + 1)))) :=
          (measurable_snd.comp measurable_snd).prodMk h2
        exact hg.comp hf
      have hepoch : ∀ n : ℕ, Measurable (epoch n : Sample S → ℝ) := by
        intro n
        unfold epoch
        exact Finset.measurable_sum _ fun k _ => hlife k
      have hocc : ∀ t : ℝ, MeasurableSet {ω : Sample S | Occupies μ t ω} := by
        intro t
        have : {ω : Sample S | Occupies μ t ω} = ⋃ n : ℕ,
            ((fun ω : Sample S => state ω n) ⁻¹' {μ}) ∩ {ω | epoch n ω ≤ t} ∩
              {ω | t < epoch (n + 1) ω} := by
          ext ω; simp [Occupies, and_assoc]
        rw [this]
        exact MeasurableSet.iUnion fun n =>
          ((hstate n (measurableSet_singleton μ)).inter (measurableSet_le (hepoch n) measurable_const)).inter
            (measurableSet_lt measurable_const (hepoch (n + 1)))
      have hepochM : ∀ n : ℕ, Measurable (fun q : ℝ × Sample S => epoch n q.2) :=
        fun n => (hepoch n).comp measurable_snd
      have hlife0 : ∀ n (ω : Sample S), 0 ≤ lifetime n ω := fun n ω => NNReal.coe_nonneg _
      have hepoch0 : ∀ n (ω : Sample S), 0 ≤ epoch n ω := fun n ω =>
        Finset.sum_nonneg fun k _ => hlife0 k ω
      have hpm : ∀ β : PMF S, Measurable (occupation M β μ) := by
        intro β
        have hs : MeasurableSet {q : ℝ × Sample S | Occupies μ q.1 q.2} := by
          have : {q : ℝ × Sample S | Occupies μ q.1 q.2} = ⋃ n : ℕ,
              ((fun q : ℝ × Sample S => state q.2 n) ⁻¹' {μ}) ∩ {q | epoch n q.2 ≤ q.1} ∩
                {q | q.1 < epoch (n + 1) q.2} := by
            ext q; simp [Occupies, and_assoc]
          rw [this]
          exact MeasurableSet.iUnion fun n =>
            ((((hstate n).comp measurable_snd) (measurableSet_singleton μ)).inter
              (measurableSet_le (hepochM n) measurable_fst)).inter
              (measurableSet_lt measurable_fst (hepochM (n + 1)))
        exact measurable_measure_prodMk_left hs
      have hp1 : ∀ (β : PMF S) t, occupation M β μ t ≤ 1 := fun β t => prob_le_one
      have hp0 : ∀ (β : PMF S) t, t < 0 → occupation M β μ t = 0 := by
        intro β t ht
        have : {ω : Sample S | Occupies μ t ω} = ∅ := by
          ext ω
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨n, _, h1, _⟩
          exact absurd (hepoch0 n ω) (by linarith)
        simp [occupation, this]
      obtain ⟨z, hzdef⟩ : ∃ z : ℝ → ℝ≥0∞, z = fun t =>
          if t < 0 then 0 else law M (PMF.pure μ) {ω | t < lifetime 0 ω} := ⟨_, rfl⟩
      have hanti : Antitone (fun t : ℝ => law M (PMF.pure μ) {ω | t < lifetime 0 ω}) := by
        intro s t hst
        exact measure_mono fun ω (hω : t < lifetime 0 ω) => lt_of_le_of_lt hst hω
      have hzm : Measurable z := by
        rw [hzdef]
        exact Measurable.ite measurableSet_Iio measurable_const hanti.measurable
      have hza : AntitoneOn z (Set.Ici 0) := by
        intro s hs t ht hst
        simp only [hzdef, if_false, not_lt.2 (Set.mem_Ici.1 hs),
          not_lt.2 (Set.mem_Ici.1 ht)]
        exact hanti hst
      have hz0 : ∀ t, t < 0 → z t = 0 := by
        intro t ht; simp [hzdef, ht]
      have hwaitP : ∀ i j, IsProbabilityMeasure (M.wait i j) := M.wait_probability
      have hzint : ∫⁻ t in Set.Ioi 0, z t = meanWait M μ := by
        have h1 : ∫⁻ t in Set.Ioi 0, z t =
            ∫⁻ t in Set.Ioi 0, law M (PMF.pure μ) {ω | t < lifetime 0 ω} := by
          refine setLIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
          simp [hzdef, not_lt.2 (le_of_lt (Set.mem_Ioi.1 ht))]
        rw [h1, ← lintegral_eq_lintegral_meas_lt (law M (PMF.pure μ))
          (Filter.Eventually.of_forall (hlife0 0)) (hlife 0).aemeasurable]
        have hof : Measurable (fun ω : Sample S => ENNReal.ofReal (lifetime 0 ω)) :=
          (hlife 0).ennreal_ofReal
        unfold law
        rw [lintegral_prod _ hof.aemeasurable, PMF.toMeasure_pure, lintegral_dirac]
        have hof2 : Measurable (fun y : (ℕ × S → S) × (ℕ × S × S → ℝ≥0) =>
            ENNReal.ofReal (lifetime 0 ((μ, y) : Sample S))) :=
          hof.comp measurable_prodMk_left
        rw [lintegral_prod _ hof2.aemeasurable]
        have hin : ∀ a : ℕ × S → S,
            ∫⁻ b, ENNReal.ofReal (lifetime 0 ((μ, (a, b)) : Sample S))
              ∂(Measure.infinitePi (fun k : ℕ × S × S => M.wait k.2.1 k.2.2)) =
            edgeMean M μ (a (0, μ)) := by
          intro a
          have he : ∀ b : ℕ × S × S → ℝ≥0, ENNReal.ofReal (lifetime 0 ((μ, (a, b)) : Sample S)) =
              ((b (0, μ, a (0, μ)) : ℝ≥0) : ℝ≥0∞) := by
            intro b; simp [lifetime, state, ENNReal.ofReal_coe_nnreal]
          simp_rw [he]
          have hmap := Measure.infinitePi_map_eval (fun k : ℕ × S × S => M.wait k.2.1 k.2.2)
            (0, μ, a (0, μ))
          have hm2 := lintegral_map (μ := Measure.infinitePi
            (fun k : ℕ × S × S => M.wait k.2.1 k.2.2)) measurable_coe_nnreal_ennreal
            (measurable_pi_apply (X := fun _ : ℕ × S × S => ℝ≥0) ((0, μ, a (0, μ)) : ℕ × S × S))
          rw [hmap] at hm2
          exact hm2.symm
        simp_rw [hin]
        have hmap := Measure.infinitePi_map_eval (fun k : ℕ × S => (M.transition k.2).toMeasure)
          ((0, μ) : ℕ × S)
        have : ∫⁻ a, edgeMean M μ (a (0, μ))
            ∂(Measure.infinitePi (fun k : ℕ × S => (M.transition k.2).toMeasure)) =
            ∫⁻ j, edgeMean M μ j ∂(M.transition μ).toMeasure := by
          rw [← hmap, lintegral_map (measurable_of_countable _) (measurable_pi_apply _)]
        rw [this, lintegral_countable', meanWait]
        refine tsum_congr fun j => ?_
        rw [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton j), mul_comm]
      have hAm : MeasurableSet {ω : Sample S | ∃ n : ℕ, 0 < n ∧ state ω n = μ} := by
        have : {ω : Sample S | ∃ n : ℕ, 0 < n ∧ state ω n = μ} = ⋃ n : ℕ, ⋃ _ : 0 < n,
            ((fun ω : Sample S => state ω n) ⁻¹' {μ}) := by
          ext ω; simp
        rw [this]
        exact MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ =>
          hstate n (measurableSet_singleton μ)
      -- dominated convergence for shifted bounded functions
      have hDC : ∀ (ν : Measure (Sample S)) [IsFiniteMeasure ν] (E : Sample S → ℝ)
          (hE : Measurable E) (g : ℝ → ℝ≥0∞) (hg : Measurable g) (hg1 : ∀ t, g t ≤ 1) (l : ℝ≥0∞)
          (hgl : Tendsto g atTop (𝓝 l)),
          Tendsto (fun t => ∫⁻ ω, g (t - E ω) ∂ν) atTop (𝓝 (l * ν Set.univ)) := by
        intro ν _ E hE g hg hg1 l hgl
        rw [← lintegral_const]
        refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_ ?_ ?_
        · exact Filter.Eventually.of_forall fun t => hg.comp (measurable_const.sub hE)
        · exact Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall fun ω => hg1 _
        · simp
        · refine Filter.Eventually.of_forall fun ω => hgl.comp ?_
          exact tendsto_atTop_add_const_right _ (-(E ω)) tendsto_id
      -- transfer from the pure initial law to the general one
      have hTransfer : ∀ l : ℝ≥0∞, Tendsto (occupation M (PMF.pure μ) μ) atTop (𝓝 l) →
          Tendsto (occupation M α μ) atTop (𝓝 (l * entryProbability M α μ)) := by
        intro l hl
        obtain ⟨⟨E, hEm, hE0, hEeq⟩, -⟩ := hR12 α
        have h := hDC ((law M α).restrict {ω | ∃ n : ℕ, state ω n = μ}) E hEm _
          (hpm (PMF.pure μ)) (hp1 _) l hl
        rw [Measure.restrict_apply_univ] at h
        refine h.congr fun t => (hEeq t).symm
      obtain ⟨-, R, hRm, hR0, hRret, hReq⟩ := hR12 α
      have hReq' : ∀ t, occupation M (PMF.pure μ) μ t = z t +
          ∫⁻ ω in {ω | ∃ n : ℕ, 0 < n ∧ state ω n = μ},
              occupation M (PMF.pure μ) μ (t - R ω) ∂law M (PMF.pure μ) := by
        intro t; rw [hReq t, hzdef]
      have hA : Persistent M μ →
          Tendsto (occupation M α μ) atTop
            (𝓝 (entryProbability M α μ * meanWait M μ / meanReturn M μ)) := by
        intro hP
        have hNP := h_nonperiodic hP
        have hae : ∀ᵐ ω ∂law M (PMF.pure μ), ω ∈ {ω : Sample S | ∃ n : ℕ, 0 < n ∧ state ω n = μ} :=
          (mem_ae_iff_prob_eq_one hAm).2 hP
        have hres : (law M (PMF.pure μ)).restrict {ω : Sample S | ∃ n : ℕ, 0 < n ∧ state ω n = μ} =
            law M (PMF.pure μ) := Measure.restrict_eq_self_of_ae_mem hae
        have hFp : IsProbabilityMeasure ((law M (PMF.pure μ)).map R) :=
          Measure.isProbabilityMeasure_map hRm.aemeasurable
        have hmr : ∫⁻ r, ENNReal.ofReal r ∂((law M (PMF.pure μ)).map R) = meanReturn M μ := by
          rw [lintegral_map ENNReal.measurable_ofReal hRm, meanReturn]
          refine lintegral_congr_ae ?_
          filter_upwards [hae] with ω hω
          exact (hRret ω hω).symm
        have hlim := hKRT ((law M (PMF.pure μ)).map R) (by
            rw [Measure.map_apply hRm measurableSet_Iio]
            have : R ⁻¹' Set.Iio 0 = ∅ := by
              ext ω; simp [hR0 ω]
            simp [this])
          (by
            intro d hd hcon
            refine hNP d hd ?_
            have hcon' := ae_of_ae_map hRm.aemeasurable hcon
            filter_upwards [hae, hcon'] with ω hω hk
            obtain ⟨k, hk⟩ := hk
            exact ⟨k, by rw [hRret ω hω, hk]⟩)
          z (occupation M (PMF.pure μ) μ) hzm (hpm _) hza hz0 (hp0 _) (hp1 _)
          (by
            intro t
            rw [hReq' t, hres, lintegral_map (f := fun r => occupation M (PMF.pure μ) μ (t - r))
              ((hpm _).comp (measurable_const.sub measurable_id)) hRm])
          (by rw [hzint]; exact h_mean)
        rw [hzint, hmr] at hlim
        have h := hTransfer _ hlim
        rwa [mul_comm, ← mul_div_assoc] at h
      have hC : ¬ Persistent M μ → Tendsto (occupation M α μ) atTop (𝓝 0) := by
        intro hP
        have hr : law M (PMF.pure μ) {ω : Sample S | ∃ n : ℕ, 0 < n ∧ state ω n = μ} < 1 :=
          lt_of_le_of_ne prob_le_one hP
        have hzt : Tendsto z atTop (𝓝 0) := by
          have h1 : Tendsto (fun t : ℝ => ∫⁻ ω, (if t < lifetime 0 ω then 1 else 0 : ℝ≥0∞)
              ∂law M (PMF.pure μ)) atTop (𝓝 (∫⁻ ω, 0 ∂law M (PMF.pure μ))) := by
            refine tendsto_lintegral_filter_of_dominated_convergence (fun _ => 1) ?_ ?_ ?_ ?_
            · exact Filter.Eventually.of_forall fun t =>
                Measurable.ite (measurableSet_lt measurable_const (hlife 0)) measurable_const
                  measurable_const
            · refine Filter.Eventually.of_forall fun t => Filter.Eventually.of_forall fun ω => ?_
              split_ifs <;> simp
            · simp
            · refine Filter.Eventually.of_forall fun ω => ?_
              refine tendsto_const_nhds.congr' ?_
              filter_upwards [eventually_ge_atTop (lifetime 0 ω)] with t ht
              simp [not_lt.2 ht]
          rw [lintegral_zero] at h1
          refine h1.congr' ?_
          filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
          rw [hzdef]
          simp only [not_lt.2 ht, if_false]
          have hms : MeasurableSet {ω : Sample S | t < lifetime 0 ω} :=
            measurableSet_lt measurable_const (hlife 0)
          rw [← lintegral_indicator_one hms]
          refine lintegral_congr fun ω => ?_
          simp [Set.indicator_apply]
        obtain ⟨q, hq⟩ : ∃ q : ℝ → ℝ≥0∞, q = fun t => ⨆ s : Set.Ici t,
          occupation M (PMF.pure μ) μ s := ⟨_, rfl⟩
        have hqle : ∀ s t, t ≤ s → occupation M (PMF.pure μ) μ s ≤ q t := by
          intro s t hst
          rw [hq]
          exact le_iSup (fun s : Set.Ici t => occupation M (PMF.pure μ) μ s) ⟨s, hst⟩
        have hqanti : Antitone q := by
          intro s t hst
          conv_lhs => rw [hq]
          exact iSup_le fun u => hqle u s (hst.trans u.2)
        have hq1 : ∀ t, q t ≤ 1 := by
          intro t; rw [hq]; exact iSup_le fun u => hp1 _ _
        have hqlim : Tendsto q atTop (𝓝 (⨅ t, q t)) := tendsto_atTop_iInf hqanti
        have hqineq : ∀ t, 0 ≤ t → q t ≤ z t +
            ∫⁻ ω, q (t - R ω) ∂(law M (PMF.pure μ)).restrict
              {ω : Sample S | ∃ n : ℕ, 0 < n ∧ state ω n = μ} := by
          intro t ht
          conv_lhs => rw [hq]
          refine iSup_le fun u => ?_
          have hu : t ≤ (u : ℝ) := u.2
          rw [hReq' u]
          refine add_le_add (hza ht (ht.trans hu) hu) (lintegral_mono fun ω => ?_)
          exact hqle _ _ (by linarith)
        have hl := hDC ((law M (PMF.pure μ)).restrict
              {ω : Sample S | ∃ n : ℕ, 0 < n ∧ state ω n = μ}) R hRm q hqanti.measurable hq1 _ hqlim
        rw [Measure.restrict_apply_univ] at hl
        have hle := le_of_tendsto_of_tendsto hqlim (hzt.add hl)
          (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht using hqineq t ht)
        rw [zero_add] at hle
        have hL1 : (⨅ t, q t) ≤ 1 := (iInf_le q 0).trans (hq1 0)
        have hL0 : (⨅ t, q t) = 0 := by
          by_contra hne
          have hlt := ENNReal.mul_lt_mul_right hne (ne_top_of_le_ne_top ENNReal.one_ne_top hL1) hr
          rw [mul_one] at hlt
          exact absurd hle (not_le.2 hlt)
        rw [hL0] at hqlim
        have hpz : Tendsto (occupation M (PMF.pure μ) μ) atTop (𝓝 0) :=
          tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hqlim (fun t => bot_le)
            (fun t => hqle t t le_rfl)
        have h := hTransfer _ hpz
        rwa [zero_mul] at h
      refine ⟨hA, ?_, hC⟩
      intro hl
      by_cases hP : Persistent M μ
      · have h := hA hP
        rwa [hl, ENNReal.div_top] at h
      · exact hC hP
