-- Prove2me | solution 1 for MinimaxAltRegret.Main.theorem_4_2_optionI
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T15:17:33.858592+00:00
-- url     : https://prove2.me/submissions/0c9a9150-3212-44c0-b501-2385feb90997

import Theorems.hex_4a.hex_41.Thm_MinimaxAltRegret_Main_proposition_C_1
import Theorems.hex_93.hex_7e.Thm_MinimaxAltRegret_Main_continuous_density_regret_bound
import Theorems.hex_0a.hex_e1.Thm_MinimaxAltRegret_Main_continuous_eq20_bounds

noncomputable section

open MeasureTheory
open scoped BigOperators ENNReal

namespace MinimaxAltRegret.Main

section CI
variable {d : ℕ} {X : Set (Point d)}

lemma CI_vol (hX : convexBody X) : 0 < volume X ∧ volume X < ⊤ := by
  obtain ⟨hc, _, hi⟩ := hX
  refine ⟨?_, hc.measure_lt_top⟩
  obtain ⟨x, hx⟩ := hi
  have := (isOpen_interior).measure_pos (μ := volume) ⟨x, hx⟩
  exact lt_of_lt_of_le this (measure_mono interior_subset)

lemma CI_fin (hX : convexBody X) : IsFiniteMeasure (bodyMeasure X) := by
  unfold bodyMeasure; exact isFiniteMeasure_restrict.2 (CI_vol hX).2.ne

lemma CI_int_ae (hX : convexBody X) : interior X =ᵐ[volume] X := by
  refine (ae_eq_set).2 ⟨?_, ?_⟩
  · simp [Set.sdiff_eq_empty.2 interior_subset]
  · apply measure_mono_null _ (hX.2.1.addHaar_frontier volume)
    intro x hx
    exact ⟨subset_closure hx.1, hx.2⟩

lemma CI_aesm (hX : convexBody X) {g : Point d → ℝ}
    (hg : ConvexOn ℝ X g) : AEStronglyMeasurable g (bodyMeasure X) := by
  unfold bodyMeasure
  rw [← Measure.restrict_congr_set (CI_int_ae hX)]
  exact (hg.continuousOn_interior).aestronglyMeasurable isOpen_interior.measurableSet

lemma CI_ae_int (hX : convexBody X) : ∀ᵐ x ∂bodyMeasure X, x ∈ interior X := by
  unfold bodyMeasure
  rw [← Measure.restrict_congr_set (CI_int_ae hX)]
  exact ae_restrict_mem isOpen_interior.measurableSet

lemma CI_ae (hX : convexBody X) {P : Point d → Prop} (h : ∀ x ∈ X, P x) :
    ∀ᵐ x ∂bodyMeasure X, P x :=
  (CI_ae_int hX).mono (fun x hx => h x (interior_subset hx))

/-- closure of the interior epigraph: points over interior points satisfy the inequality -/
lemma CI_closure_epi {g : Point d → ℝ} (hg : ConvexOn ℝ X g) {b : Point d} {s : ℝ}
    (hb : b ∈ interior X)
    (h : (b, s) ∈ closure {q : Point d × ℝ | q.1 ∈ interior X ∧ g q.1 ≤ q.2}) : g b ≤ s := by
  by_contra hlt
  push Not at hlt
  set ε := (g b - s) / 2 with hε
  have hε0 : 0 < ε := by rw [hε]; linarith
  have hcont : ContinuousAt g b :=
    (hg.continuousOn_interior).continuousAt (isOpen_interior.mem_nhds hb)
  have hV : g ⁻¹' Set.Ioi (g b - ε) ∈ nhds b :=
    hcont.preimage_mem_nhds (Ioi_mem_nhds (by linarith))
  have hN : (g ⁻¹' Set.Ioi (g b - ε)) ×ˢ Set.Iio (s + ε) ∈ nhds (b, s) :=
    prod_mem_nhds hV (Iio_mem_nhds (by linarith))
  obtain ⟨q, hqN, hqS⟩ := mem_closure_iff_nhds.1 h _ hN
  have h1 : g b - ε < g q.1 := hqN.1
  have h2 : q.2 < s + ε := hqN.2
  have h3 := hqS.2
  rw [hε] at h1 h2
  linarith

theorem CI_jensen (hX : convexBody X) (p : Point d → ℝ) (hp : bodyDensity X p)
    (hpos : ∀ x ∈ X, 0 < p x) (g : Point d → ℝ) (hg : ConvexOn ℝ X g) (C : ℝ)
    (hgb : ∀ x ∈ X, |g x| ≤ C) :
    (∫ x, p x • x ∂bodyMeasure X) ∈ interior X ∧
      g (∫ x, p x • x ∂bodyMeasure X) ≤ ∫ x, p x * g x ∂bodyMeasure X := by
  have hfin := CI_fin hX
  set μ := bodyMeasure X with hμ
  obtain ⟨hpi, hpnn, hp1⟩ := hp
  set ν := μ.withDensity (fun x => ENNReal.ofReal (p x)) with hν
  have hac : ν ≪ μ := withDensity_absolutelyContinuous _ _
  have hνprob : IsProbabilityMeasure ν := by
    constructor
    rw [hν, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal hpi (CI_ae hX hpnn), hp1, ENNReal.ofReal_one]
  have hνint : ∀ᵐ x ∂ν, x ∈ interior X := hac.ae_le (CI_ae_int hX)
  have hpm : AEMeasurable (fun x => ENNReal.ofReal (p x)) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable hpi.aestronglyMeasurable.aemeasurable
  have hint_eq : ∀ {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (F : Point d → E),
      ∫ x, F x ∂ν = ∫ x, p x • F x ∂μ := by
    intro E _ _ F
    rw [hν, integral_withDensity_eq_integral_toReal_smul₀ hpm
      (Filter.Eventually.of_forall (fun x => ENNReal.ofReal_lt_top))]
    refine integral_congr_ae ((CI_ae hX hpnn).mono (fun x hx => ?_))
    simp only [ENNReal.toReal_ofReal hx]
  obtain ⟨M, hM⟩ := hX.1.isBounded.exists_norm_le
  have hidi : Integrable (fun x : Point d => x) ν := by
    refine Integrable.mono' (integrable_const M) aestronglyMeasurable_id ?_
    exact hνint.mono (fun x hx => hM x (interior_subset hx))
  have hgi : Integrable g ν := by
    refine Integrable.mono' (integrable_const C) ((CI_aesm hX hg).mono_ac hac) ?_
    exact hνint.mono (fun x hx => by rw [Real.norm_eq_abs]; exact hgb x (interior_subset hx))
  -- barycenter in the interior
  obtain ⟨c, hc⟩ := hX.2.2
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 isOpen_interior c hc
  set B := Metric.ball c (ε/2) with hB
  have hBsub : B ⊆ X := fun y hy =>
    interior_subset (hball (Metric.ball_subset_ball (by linarith) hy))
  have hνB : ν B ≠ 0 := by
    rw [hν, withDensity_apply _ measurableSet_ball]
    have hμB : μ B ≠ 0 := by
      rw [hμ]; unfold bodyMeasure
      rw [Measure.restrict_apply measurableSet_ball, Set.inter_eq_left.2 hBsub]
      exact (Metric.measure_ball_pos volume c (by linarith)).ne'
    rw [Ne, MeasureTheory.lintegral_eq_zero_iff' (hpm.restrict)]
    intro h0
    have hz : μ.restrict B {x | ENNReal.ofReal (p x) ≠ 0} = 0 := by
      rw [← ae_iff]; simpa [Filter.EventuallyEq] using h0
    rw [Measure.restrict_apply' measurableSet_ball] at hz
    apply hμB
    have hset : {x | ENNReal.ofReal (p x) ≠ 0} ∩ B = B := by
      ext x; constructor
      · exact fun h => h.2
      · intro hx; refine ⟨?_, hx⟩; simp [hpos x (hBsub hx)]
    rw [hset] at hz; exact hz
  have hbar : (⨍ x, x ∂ν) ∈ interior X := by
    refine hX.2.1.average_mem_interior_of_set hνB ?_ hidi ?_
    · exact hνint.mono (fun x hx => interior_subset hx)
    · have hcl := (convex_ball c (ε/2)).set_average_mem_closure hνB (measure_ne_top _ _)
        (ae_restrict_mem measurableSet_ball) hidi.integrableOn
      rw [closure_ball c (by linarith : ε/2 ≠ 0)] at hcl
      exact hball (Metric.closedBall_subset_ball (by linarith) hcl)
  rw [average_eq_integral, hint_eq] at hbar
  refine ⟨hbar, ?_⟩
  -- Jensen through the closed convex hull of the interior epigraph
  set S := {q : Point d × ℝ | q.1 ∈ interior X ∧ g q.1 ≤ q.2} with hS
  have hSconv : Convex ℝ S :=
    (hg.subset interior_subset hX.2.1.interior).convex_epigraph
  have hmem : (∫ x, (x, g x) ∂ν) ∈ closure S := by
    refine hSconv.closure.integral_mem isClosed_closure ?_ (hidi.prodMk hgi)
    exact hνint.mono (fun x hx => subset_closure ⟨hx, le_rfl⟩)
  rw [integral_pair hidi hgi, hint_eq, hint_eq] at hmem
  simp only [smul_eq_mul] at hmem
  exact CI_closure_epi hg hbar hmem

end CI

lemma CI_padded_convex {d T : ℕ} {X : Set (Point d)} (hXc : Convex ℝ X) {f : ℕ → Point d → ℝ}
    (hf : convexLosses X T f) (s : ℕ) :
    ConvexOn ℝ X (continuousPadded T f s) ∧ ∀ x ∈ X, continuousPadded T f s x ∈ Set.Icc (-1:ℝ) 1 := by
  unfold continuousPadded
  split_ifs with h
  · exact hf s h
  · exact ⟨convexOn_const 0 hXc, fun x _ => by simp⟩

lemma CI_previous_convex {d T : ℕ} {X : Set (Point d)} (hXc : Convex ℝ X)
    {f : ℕ → Point d → ℝ} (hf : convexLosses X T f) (s : ℕ) :
    ConvexOn ℝ X (continuousPrevious T f s) ∧
      ∀ x ∈ X, continuousPrevious T f s x ∈ Set.Icc (-1:ℝ) 1 := by
  cases s with
  | zero => exact ⟨convexOn_const 0 hXc, fun x _ => by simp [continuousPrevious]⟩
  | succ k => exact CI_padded_convex hXc hf k

lemma CI_reindex {d T : ℕ} (f : ℕ → Point d → ℝ) (x : ℕ → Point d) :
    ∑ t ∈ Finset.range T, (f t (x t) + f t (x (t+1))) =
      ∑ t ∈ Finset.range (T+1), (continuousPrevious T f t (x t) + continuousPadded T f t (x t)) := by
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_range_succ' (fun t => continuousPrevious T f t (x t)),
    Finset.sum_range_succ (fun t => continuousPadded T f t (x t))]
  have h1 : ∀ s ∈ Finset.range T, continuousPadded T f s (x s) = f s (x s) := by
    intro s hs; simp [continuousPadded, Finset.mem_range.mp hs]
  have h2 : ∀ s ∈ Finset.range T, continuousPrevious T f (s+1) (x (s+1)) = f s (x (s+1)) := by
    intro s hs; simp [continuousPrevious, continuousPadded, Finset.mem_range.mp hs]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2]
  simp [continuousPrevious, continuousPadded]
  ring

theorem CI_optionI :
  ∀ (d T : ℕ), 0 < d → 0 < T → ∀ X : Set (Point d), convexBody X →
  ∀ f : ℕ → Point d → ℝ, convexLosses X T f →
      (∀ t ≤ T, continuousAlgorithmI X T f t ∈ X) ∧
      continuousUpperBounds d T (alternatingRegret X T f (continuousAlgorithmI X T f)) := by
  intro d T hd hT X hX f hf
  set x := continuousAlgorithmI X T f with hxdef
  -- per-round facts
  have key : ∀ t ≤ T, x t ∈ interior X ∧
      (continuousPrevious T f t (x t) + continuousPadded T f t (x t)) ≤
        ∫ y, continuousDensity X T f t y *
          (continuousPrevious T f t y + continuousPadded T f t y) ∂bodyMeasure X := by
    intro t ht
    obtain ⟨hdens, hΓ, _⟩ := proposition_C_1 d T hd hT X hX f hf t ht
    have hZ : 0 < ∫ y, Real.exp ((1/10) * continuousScore T f t y) ∂bodyMeasure X := by
      have h0 : 0 ≤ ∫ y, Real.exp ((1/10) * continuousScore T f t y) ∂bodyMeasure X :=
        integral_nonneg (fun y => (Real.exp_pos _).le)
      rcases h0.lt_or_eq with h | h
      · exact h
      · exfalso
        have h1 := hdens.2.2
        have : continuousDensity X T f t = fun _ => 0 := by
          funext y
          simp only [continuousDensity, continuousCorrection, continuousEW]
          rw [← h, div_zero, zero_mul]
        rw [this] at h1; simp at h1
    have hpos : ∀ y ∈ X, 0 < continuousDensity X T f t y := by
      intro y hy
      exact mul_pos (div_pos (Real.exp_pos _) hZ) (hΓ y hy).1
    have hgc : ConvexOn ℝ X (fun y => continuousPrevious T f t y + continuousPadded T f t y) :=
      (CI_previous_convex hX.2.1 hf t).1.add (CI_padded_convex hX.2.1 hf t).1
    have hgb : ∀ y ∈ X, |continuousPrevious T f t y + continuousPadded T f t y| ≤ 2 := by
      intro y hy
      have h1 := (CI_previous_convex hX.2.1 hf t).2 y hy
      have h2 := (CI_padded_convex hX.2.1 hf t).2 y hy
      rw [abs_le]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    exact CI_jensen hX _ hdens hpos _ hgc 2 hgb
  have hxX : ∀ t ≤ T, x t ∈ X := fun t ht => interior_subset (key t ht).1
  refine ⟨hxX, ?_⟩
  have hXne : X.Nonempty := hX.2.2.mono interior_subset
  have hbound : ∀ u ∈ X,
      (∑ t ∈ Finset.range T, (f t (x t) + f t (x (t+1)) - 2 * f t u)) ≤ 4 * (T:ℝ) ∧
      ∀ δ : ℝ, 0 < δ → δ < 1 →
      (∑ t ∈ Finset.range T, (f t (x t) + f t (x (t+1)) - 2 * f t u)) ≤
        4*(T : ℝ)*δ + 10*(d : ℝ)*Real.log (1/δ) := by
    intro u hu
    constructor
    · calc (∑ t ∈ Finset.range T, (f t (x t) + f t (x (t+1)) - 2 * f t u))
          ≤ ∑ t ∈ Finset.range T, (4:ℝ) := by
            apply Finset.sum_le_sum; intro t ht
            have htT := Finset.mem_range.mp ht
            have a1 := (hf t htT).2 (x t) (hxX t htT.le)
            have a2 := (hf t htT).2 (x (t+1)) (hxX (t+1) htT)
            have a3 := (hf t htT).2 u hu
            linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]
        _ = 4 * T := by simp; ring
    · intro δ hδ hδ1
      have hdb := continuous_density_regret_bound d T hd hT X hX f hf u hu δ hδ hδ1
      have hJ : ∑ t ∈ Finset.range (T+1),
          (continuousPrevious T f t (x t) + continuousPadded T f t (x t)) ≤
          ∑ t ∈ Finset.range (T+1), ∫ y, continuousDensity X T f t y *
            (continuousPrevious T f t y + continuousPadded T f t y) ∂bodyMeasure X :=
        Finset.sum_le_sum (fun t ht =>
          (key t (Nat.lt_succ_iff.mp (Finset.mem_range.mp ht))).2)
      have hre := CI_reindex (T := T) f x
      have hsplit : (∑ t ∈ Finset.range T, (f t (x t) + f t (x (t+1)) - 2 * f t u)) =
          (∑ t ∈ Finset.range T, (f t (x t) + f t (x (t+1)))) -
            2 * ∑ t ∈ Finset.range T, f t u := by
        rw [Finset.sum_sub_distrib, Finset.mul_sum]
      rw [hsplit, hre]
      linarith
  apply continuous_eq20_bounds d T hd hT
  · apply csSup_le (hXne.image _)
    rintro _ ⟨u, hu, rfl⟩
    exact (hbound u hu).1
  · intro δ hδ hδ1
    apply csSup_le (hXne.image _)
    rintro _ ⟨u, hu, rfl⟩
    exact (hbound u hu).2 δ hδ hδ1

end MinimaxAltRegret.Main

open MinimaxAltRegret.Main in
theorem solution :
  ∀ (d T : ℕ), 0 < d → 0 < T → ∀ X : Set (Point d), convexBody X →
  ∀ f : ℕ → Point d → ℝ, convexLosses X T f →
      (∀ t ≤ T, continuousAlgorithmI X T f t ∈ X) ∧
      continuousUpperBounds d T (alternatingRegret X T f (continuousAlgorithmI X T f)) :=
  CI_optionI
