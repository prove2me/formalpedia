-- Prove2me | solution 1 for EthierKurtz.diffusion_limit_of_localized_generator
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-27T14:57:43.431216+00:00
-- url     : https://prove2.me/submissions/faac9c8a-2775-4a2f-9c1d-fbae6c65d843

import Theorems.hex_4b.hex_e4.Thm_EthierKurtz_diffusionExit_stopped_cadlag
import Theorems.hex_a4.hex_8e.Thm_EthierKurtz_compact_containment_of_modulus
import Theorems.hex_0a.hex_e5.Thm_EthierKurtz_cadlag_subsequence_coupling
import Theorems.hex_5d.hex_6e.Thm_EthierKurtz_cadlag_coupling_of_fdd_and_modulus
import Theorems.hex_29.hex_4e.Thm_EthierKurtz_path_integral_measurable
import Theorems.hex_4a.hex_88.Thm_EthierKurtz_coupled_generator_identity_limit
import Theorems.hex_d4.hex_78.Thm_EthierKurtz_isContinuousDiffusionLaw_of_bcf_tests
import Theorems.hex_9a.hex_79.Thm_EthierKurtz_localized_diffusion_exit_prob

set_option autoImplicit true

open MeasureTheory ProbabilityTheory Filter TopologicalSpace
open scoped ENNReal NNReal Topology BigOperators ContDiff

namespace EthierKurtz.M1aux

variable {E : Type*} [NormedAddCommGroup E]

lemma exists_lt_iff_rat {y : ℝ≥0 → E} (hy : ∀ t, ContinuousWithinAt y (Set.Ici t) t)
    {g : E → ℝ} (hg : Continuous g) (c : ℝ) (T : ℝ≥0) :
    (∃ t, t ≤ T ∧ c < g (y t)) ↔
      (c < g (y T) ∨ ∃ q : ℚ, (q : ℝ).toNNReal ≤ T ∧ c < g (y (q : ℝ).toNNReal)) := by
  constructor
  · rintro ⟨t, htT, ht⟩
    rcases eq_or_lt_of_le htT with h | h
    · exact Or.inl (h ▸ ht)
    · right
      have hc : ContinuousWithinAt (fun u => g (y u)) (Set.Ici t) t :=
        hg.continuousAt.comp_continuousWithinAt (hy t)
      have hev : ∀ᶠ u in 𝓝[Set.Ici t] t, c < g (y u) :=
        hc.eventually (isOpen_Ioi.mem_nhds ht)
      obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhdsWithin_iff.1 hev
      have hlt : (t : ℝ) < min ((t : ℝ) + δ) (T : ℝ) := by
        apply lt_min (by linarith) (by exact_mod_cast h)
      obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
      have hq0 : (0 : ℝ) ≤ q := le_trans t.2 hq1.le
      refine ⟨q, ?_, ?_⟩
      · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]
        exact le_trans hq2.le (min_le_right _ _)
      · apply hδ'
        refine ⟨?_, ?_⟩
        · rw [Metric.mem_ball, NNReal.dist_eq, Real.coe_toNNReal _ hq0,
            abs_of_nonneg (by linarith)]
          linarith [min_le_left ((t : ℝ) + δ) (T : ℝ)]
        · show t ≤ (q : ℝ).toNNReal
          rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ hq0]; exact hq1.le
  · rintro (h | ⟨q, hq, h⟩)
    · exact ⟨T, le_rfl, h⟩
    · exact ⟨_, hq, h⟩

/-- The measurable path event `∃ t ≤ T, c < g (y t)`, written through countably many times. -/
def evGt (g : E → ℝ) (c : ℝ) (T : ℝ≥0) : Set (ℝ≥0 → E) :=
  {y | c < g (y T)} ∪ ⋃ q : ℚ, {y | (q : ℝ).toNNReal ≤ T ∧ c < g (y (q : ℝ).toNNReal)}

lemma measurableSet_evGt [MeasurableSpace E] [OpensMeasurableSpace E] {g : E → ℝ}
    (hg : Continuous g) (c : ℝ) (T : ℝ≥0) : MeasurableSet (evGt g c T) := by
  unfold evGt
  refine MeasurableSet.union ?_ (MeasurableSet.iUnion fun q => ?_)
  · exact measurableSet_lt measurable_const (hg.measurable.comp (measurable_pi_apply T))
  · by_cases hq : (q : ℝ).toNNReal ≤ T
    · simp only [hq, true_and]
      exact measurableSet_lt measurable_const
        (hg.measurable.comp (measurable_pi_apply _))
    · simp [hq]

lemma mem_evGt_iff {y : ℝ≥0 → E} (hy : ∀ t, ContinuousWithinAt y (Set.Ici t) t)
    {g : E → ℝ} (hg : Continuous g) (c : ℝ) (T : ℝ≥0) :
    y ∈ evGt g c T ↔ ∃ t, t ≤ T ∧ c < g (y t) := by
  rw [exists_lt_iff_rat hy hg]
  simp [evGt]


section exit
variable {d : ℕ} {Ω : Type*}

lemma lt_exit_of_le (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (w : Ω)
    (hr : ∀ t, ContinuousWithinAt (fun s => X s w) (Set.Ici t) t)
    (hl : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 a))
    {c r : ℝ} (hcr : c < r) {s0 : ℝ≥0} (h : ∀ u, u ≤ s0 → ‖X u w‖ ≤ c) :
    (s0 : WithTop ℝ≥0) < diffusionExit X r w := by
  set m := (c + r) / 2 with hm
  have hcm : c < m := by rw [hm]; linarith
  have hmr : m < r := by rw [hm]; linarith
  have hc : ContinuousWithinAt (fun u => ‖X u w‖) (Set.Ici s0) s0 :=
    continuous_norm.continuousAt.comp_continuousWithinAt (hr s0)
  have hev : ∀ᶠ u in 𝓝[Set.Ici s0] s0, ‖X u w‖ < m :=
    hc.eventually (Iio_mem_nhds (lt_of_le_of_lt (h s0 le_rfl) hcm))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.mem_nhdsWithin_iff.1 hev
  have hbound : ∀ u : ℝ≥0, (u : ℝ) < s0 + δ → ‖X u w‖ ≤ m := by
    intro u hu
    rcases le_or_gt u s0 with h1 | h1
    · exact (h u h1).trans hcm.le
    · refine (hδ' ⟨?_, h1.le⟩).le
      rw [Metric.mem_ball, NNReal.dist_eq, abs_of_nonneg (by
        have := NNReal.coe_lt_coe.2 h1; linarith)]
      linarith
  set s1 : ℝ≥0 := s0 + (δ / 2).toNNReal with hs1
  have hs1r : (s1 : ℝ) = s0 + δ / 2 := by
    rw [hs1, NNReal.coe_add, Real.coe_toNNReal _ (by linarith)]
  have hlt : (s0 : WithTop ℝ≥0) < s1 := by
    exact_mod_cast (show s0 < s1 by
      rw [← NNReal.coe_lt_coe, hs1r]; linarith)
  refine lt_of_lt_of_le hlt ?_
  unfold diffusionExit
  refine le_sInf ?_
  rintro _ ⟨s, rfl, hs⟩
  by_contra hcon
  have hss : (s : ℝ) < s1 := by exact_mod_cast (not_le.1 hcon)
  have hsδ : (s : ℝ) < s0 + δ := by linarith
  rcases hs with hs | ⟨hs0, hs⟩
  · linarith [hbound s hsδ]
  · obtain ⟨a, ha⟩ := hl s hs0
    have hne : (𝓝[<] s).NeBot := nhdsLT_neBot_of_exists_lt ⟨0, hs0⟩
    have hlim : Function.leftLim (fun u => X u w) s = a := leftLim_eq_of_tendsto ha
    have hna : ‖a‖ ≤ m := by
      have := ha.norm
      refine le_of_tendsto this ?_
      filter_upwards [self_mem_nhdsWithin] with u hu
      exact hbound u (by have : (u : ℝ) < s := hu; linarith)
    rw [hlim] at hs
    linarith

lemma lt_exit_of_stopped_le (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (w : Ω)
    (hr : ∀ t, ContinuousWithinAt (fun s => X s w) (Set.Ici t) t)
    (hl : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto (fun s => X s w) (𝓝[<] t) (𝓝 a))
    {c r : ℝ} (hcr : c < r) {T : ℝ≥0}
    (h : ∀ u, u ≤ T → ‖stoppedProcess X (diffusionExit X r) u w‖ ≤ c) :
    (T : WithTop ℝ≥0) < diffusionExit X r w := by
  by_contra hcon
  push Not at hcon
  obtain ⟨s0, hs0⟩ : ∃ s0 : ℝ≥0, diffusionExit X r w = s0 := by
    cases hτ : diffusionExit X r w with
    | top => rw [hτ] at hcon; exact absurd hcon (not_le.2 (WithTop.coe_lt_top T))
    | coe s0 => exact ⟨s0, rfl⟩
  have hs0T : s0 ≤ T := by rw [hs0] at hcon; exact_mod_cast hcon
  have : (s0 : WithTop ℝ≥0) < diffusionExit X r w := by
    refine lt_exit_of_le X w hr hl hcr (fun u hu => ?_)
    have := h u (hu.trans hs0T)
    rwa [stoppedProcess_eq_of_le (by rw [hs0]; exact_mod_cast hu)] at this
  rw [hs0] at this
  exact lt_irrefl _ this

lemma stopped_eq_of_lt_exit (X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (w : Ω) {r : ℝ}
    {T : ℝ≥0} (hT : (T : WithTop ℝ≥0) < diffusionExit X r w) {u : ℝ≥0} (hu : u ≤ T) :
    stoppedProcess X (diffusionExit X r) u w = X u w :=
  stoppedProcess_eq_of_le (le_trans (by exact_mod_cast hu) hT.le)

end exit


section initial
variable {d : ℕ}

/-- A bounded continuous ramp: `0` on the ball of radius `m`, `1` outside radius `m+1`. -/
noncomputable def ramp (m : ℝ) : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup (fun x => min 1 (max 0 (‖x‖ - m)))
    (by fun_prop) 1 (fun x => by
      rw [Real.norm_eq_abs, abs_le]; constructor
      · have := le_max_left 0 (‖x‖ - m); have := le_min (zero_le_one) this; linarith
      · exact min_le_left _ _)

lemma ramp_apply (m : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ramp m x = min 1 (max 0 (‖x‖ - m)) := rfl

lemma ramp_nonneg (m : ℝ) (x : EuclideanSpace ℝ (Fin d)) : 0 ≤ ramp m x := by
  rw [ramp_apply]; exact le_min zero_le_one (le_max_left _ _)

lemma ramp_le_indicator (m : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ramp m x ≤ Set.indicator {x | m < ‖x‖} (fun _ => (1 : ℝ)) x := by
  rw [ramp_apply]
  by_cases h : m < ‖x‖
  · simp [h]
  · simp only [Set.indicator_of_notMem (show x ∉ {x | m < ‖x‖} from h)]
    push Not at h
    have : max 0 (‖x‖ - m) = 0 := max_eq_left (by linarith)
    rw [this]; simp

lemma indicator_le_ramp (m : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Set.indicator {x | m + 1 < ‖x‖} (fun _ => (1 : ℝ)) x ≤ ramp m x := by
  rw [ramp_apply]
  by_cases h : m + 1 < ‖x‖
  · simp only [Set.indicator_of_mem (show x ∈ {x | m + 1 < ‖x‖} from h)]
    have : max 0 (‖x‖ - m) = ‖x‖ - m := max_eq_right (by linarith)
    rw [this, min_eq_left (by linarith)]
  · simp only [Set.indicator_of_notMem (show x ∉ {x | m + 1 < ‖x‖} from h)]
    exact le_min zero_le_one (le_max_left _ _)

lemma initial_tight {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X0 : ∀ n, Ω n → EuclideanSpace ℝ (Fin d)) (hX0 : ∀ n, Measurable (X0 n))
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hinitial : ∀ f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      Tendsto (fun n => ∫ w, f (X0 n w) ∂P n) atTop (𝓝 (∫ x, f x ∂ν)))
    (η : ℝ) (hη : 0 < η) :
    ∃ R : ℝ, ∀ᶠ n in atTop, P n {w | R < ‖X0 n w‖} ≤ ENNReal.ofReal η := by
  -- tail of ν
  have hanti : Antitone (fun m : ℕ => {x : EuclideanSpace ℝ (Fin d) | (m : ℝ) < ‖x‖}) := by
    intro i j hij x hx
    simp only [Set.mem_ofPred_eq] at hx ⊢
    exact lt_of_le_of_lt (by exact_mod_cast hij) hx
  have hinter : (⋂ m : ℕ, {x : EuclideanSpace ℝ (Fin d) | (m : ℝ) < ‖x‖}) = ∅ := by
    ext x
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_forall,
      not_lt]
    obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
    exact ⟨m, hm⟩
  have htend := tendsto_measure_iInter_atTop (μ := (ν : Measure (EuclideanSpace ℝ (Fin d))))
    (fun m => (measurableSet_lt measurable_const measurable_norm).nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hinter, measure_empty] at htend
  have hη2 : (0 : ℝ≥0∞) < ENNReal.ofReal (η / 2) := ENNReal.ofReal_pos.2 (by linarith)
  obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds hη2)).exists
  -- integral of ramp
  have hint_le : ∫ x, ramp (d := d) m x ∂(ν : Measure (EuclideanSpace ℝ (Fin d))) < η / 2 := by
    calc ∫ x, ramp (d := d) m x ∂(ν : Measure (EuclideanSpace ℝ (Fin d)))
        ≤ ∫ x, Set.indicator {x : EuclideanSpace ℝ (Fin d) | (m : ℝ) < ‖x‖}
            (fun _ => (1 : ℝ)) x ∂(ν : Measure (EuclideanSpace ℝ (Fin d))) := by
          refine integral_mono (BoundedContinuousFunction.integrable _ _) ?_ (ramp_le_indicator _)
          exact (integrable_const (1 : ℝ)).indicator
            (measurableSet_lt measurable_const measurable_norm)
      _ = (ν : Measure (EuclideanSpace ℝ (Fin d))).real
            {x : EuclideanSpace ℝ (Fin d) | (m : ℝ) < ‖x‖} := by
          rw [integral_indicator (measurableSet_lt measurable_const measurable_norm),
            setIntegral_const, smul_eq_mul, mul_one]
      _ < η / 2 := by
          rw [measureReal_def]
          rw [← ENNReal.ofReal_lt_ofReal_iff_of_nonneg ENNReal.toReal_nonneg,
            ENNReal.ofReal_toReal (measure_ne_top _ _)]
          exact hm
  have hev := (hinitial (ramp (m : ℝ))).eventually (gt_mem_nhds hint_le)
  refine ⟨m + 1, hev.mono fun n hn => ?_⟩
  have hmeas : MeasurableSet {w | (m : ℝ) + 1 < ‖X0 n w‖} :=
    measurableSet_lt measurable_const (measurable_norm.comp (hX0 n))
  have h1 : (P n).real {w | (m : ℝ) + 1 < ‖X0 n w‖} ≤ ∫ w, ramp (d := d) m (X0 n w) ∂P n := by
    rw [show (P n).real {w | (m : ℝ) + 1 < ‖X0 n w‖} = ∫ w, Set.indicator
        {w | (m : ℝ) + 1 < ‖X0 n w‖} (fun _ => (1 : ℝ)) w ∂P n by
      rw [integral_indicator hmeas, setIntegral_const, smul_eq_mul, mul_one]]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hmeas) ?_ (fun w => ?_)
    · exact (BoundedContinuousFunction.integrable _ _).comp_measurable (hX0 n)
    · have := indicator_le_ramp (d := d) (m : ℝ) (X0 n w)
      simpa [Set.indicator] using this
  rw [← ENNReal.ofReal_toReal (measure_ne_top (P n) _)]
  apply ENNReal.ofReal_le_ofReal
  rw [← measureReal_def]
  linarith

end initial


section coupling
variable {d : ℕ}

abbrev CPath (d : ℕ) := {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x}
abbrev DPath (d : ℕ) := {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) //
          (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧
          ∀ t : ℝ≥0, 0 < t → ∃ v, Tendsto x (𝓝[<] t) (𝓝 v)}

lemma measurable_snd_val (n : ℕ) :
    Measurable (fun z : CPath d × (ℕ → DPath d) => (z.2 n).val) :=
  measurable_subtype_coe.comp ((measurable_pi_apply n).comp measurable_snd)

lemma measurable_fst_val : Measurable (fun z : CPath d × (ℕ → DPath d) => z.1.val) :=
  measurable_subtype_coe.comp measurable_fst

lemma conv_pointwise {Q : Measure (CPath d × (ℕ → DPath d))}
    (hconv : ∀ᵐ z ∂Q, ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T → ‖(z.2 n).val t - z.1.val t‖ < ε) :
    ∀ᵐ z ∂Q, ∀ t : ℝ≥0, Tendsto (fun n => (z.2 n).val t) atTop (𝓝 (z.1.val t)) := by
  filter_upwards [hconv] with z hz t
  rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [hz t ε hε] with n hn
  simpa using hn t le_rfl

lemma integral_path_transfer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : Measure (CPath d × (ℕ → DPath d))} (n : ℕ)
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (hY : ∀ t, Measurable (Y t))
    (hlaw : Measure.map (fun z => (z.2 n).val) Q = Measure.map (fun w t => Y t w) P)
    (F : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → ℝ) (hF : Measurable F) :
    ∫ z, F (z.2 n).val ∂Q = ∫ w, F (fun t => Y t w) ∂P := by
  have h1 := integral_map (μ := Q) (measurable_snd_val (d := d) n).aemeasurable
    hF.aestronglyMeasurable
  have h2 := integral_map (μ := P) (measurable_pi_lambda _ hY).aemeasurable
    hF.aestronglyMeasurable
  rw [← h1, ← h2, hlaw]

lemma measure_path_transfer {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Q : Measure (CPath d × (ℕ → DPath d))} (n : ℕ)
    (Y : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin d)) (hY : ∀ t, Measurable (Y t))
    (hlaw : Measure.map (fun z => (z.2 n).val) Q = Measure.map (fun w t => Y t w) P)
    (S : Set (ℝ≥0 → EuclideanSpace ℝ (Fin d))) (hS : MeasurableSet S) :
    Q {z | (z.2 n).val ∈ S} = P {w | (fun t => Y t w) ∈ S} := by
  have h1 := Measure.map_apply (μ := Q) (measurable_snd_val (d := d) n) hS
  have h2 := Measure.map_apply (μ := P) (measurable_pi_lambda _ hY) hS
  change Q ((fun z => (z.2 n).val) ⁻¹' S) = P ((fun w t => Y t w) ⁻¹' S)
  rw [← h1, hlaw, h2]

lemma coupling_initial_law {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (Y : ∀ n, ℝ≥0 → Ω n → EuclideanSpace ℝ (Fin d)) (hY : ∀ n t, Measurable (Y n t))
    (Q : Measure (CPath d × (ℕ → DPath d))) [IsProbabilityMeasure Q]
    (hlaw : ∀ n, Measure.map (fun z => (z.2 n).val) Q = Measure.map (fun w t => Y n t w) (P n))
    (hconv : ∀ᵐ z ∂Q, ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T → ‖(z.2 n).val t - z.1.val t‖ < ε)
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure ν]
    (hinit : ∀ f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      Tendsto (fun n => ∫ w, f (Y n 0 w) ∂P n) atTop (𝓝 (∫ x, f x ∂ν))) :
    Measure.map (fun z => z.1.val 0) Q = ν := by
  have hm0 : Measurable (fun z : CPath d × (ℕ → DPath d) => z.1.val 0) :=
    (measurable_pi_apply 0).comp measurable_fst_val
  have : IsProbabilityMeasure (Measure.map (fun z => z.1.val 0) Q) :=
    Measure.isProbabilityMeasure_map hm0.aemeasurable
  refine ext_of_forall_integral_eq_of_IsFiniteMeasure (fun f => ?_)
  rw [integral_map hm0.aemeasurable f.continuous.aestronglyMeasurable]
  have hlim : Tendsto (fun n => ∫ z, f ((z.2 n).val 0) ∂Q) atTop
      (𝓝 (∫ z, f (z.1.val 0) ∂Q)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖f‖) (fun n => ?_)
      (integrable_const _) (fun n => ae_of_all _ (fun z => f.norm_coe_le_norm _)) ?_
    · exact (f.continuous.measurable.comp ((measurable_pi_apply 0).comp
        (measurable_snd_val n))).aestronglyMeasurable
    · filter_upwards [conv_pointwise hconv] with z hz
      exact (f.continuous.tendsto _).comp (hz 0)
  have heq : ∀ n, ∫ z, f ((z.2 n).val 0) ∂Q = ∫ w, f (Y n 0 w) ∂P n := fun n =>
    integral_path_transfer n (Y n) (hY n) (hlaw n) (fun y => f (y 0))
      (f.continuous.measurable.comp (measurable_pi_apply 0))
  simp_rw [heq] at hlim
  exact tendsto_nhds_unique hlim (hinit f)

end coupling


section gen
variable {d : ℕ}

lemma contDiff_fderiv_apply {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (v : EuclideanSpace ℝ (Fin d)) : ContDiff ℝ ∞ (fun y => fderiv ℝ f y v) :=
  (hf.fderiv_right (m := ∞) le_rfl).clm_apply contDiff_const

lemma gen_continuous {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Continuous a) (hb : Continuous b)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) :
    Continuous (diffusionMatrixOperator a b f) := by
  unfold diffusionMatrixOperator
  refine Continuous.add (continuous_const.mul (continuous_finsetSum _ fun i _ =>
    continuous_finsetSum _ fun j _ => ?_)) ?_
  · refine Continuous.mul ?_ ?_
    · exact (continuous_apply_apply i j).comp ha
    · exact (contDiff_fderiv_apply (contDiff_fderiv_apply hf _) _).continuous
  · have h1 : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
    exact h1.clm_apply hb

lemma gen_support_subset {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    Function.support (diffusionMatrixOperator a b f) ⊆ tsupport f := by
  intro x hx
  by_contra hxs
  apply hx
  have h1 : fderiv ℝ f x = 0 := by
    exact fderiv_of_notMem_tsupport ℝ hxs
  have h2 : ∀ j, fderiv ℝ (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) x = 0 := by
    intro j
    have hsub : tsupport (fun y => fderiv ℝ f y (EuclideanSpace.single j 1)) ⊆ tsupport f := by
      apply closure_minimal _ (isClosed_tsupport _)
      intro y hy
      apply support_fderiv_subset (𝕜 := ℝ)
      intro h0; apply hy; simp [h0]
    exact fderiv_of_notMem_tsupport ℝ (fun h => hxs (hsub h))
  unfold diffusionMatrixOperator
  simp [h1, h2]

lemma gen_hasCompactSupport {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hfc : HasCompactSupport f) :
    HasCompactSupport (diffusionMatrixOperator a b f) :=
  hfc.mono' (gen_support_subset f)

lemma gen_bounded {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Continuous a) (hb : Continuous b)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f) :
    ∃ C, ∀ x, ‖diffusionMatrixOperator a b f x‖ ≤ C :=
  (gen_continuous ha hb hf).bounded_above_of_compact_support (gen_hasCompactSupport hfc)

lemma cadlag_bdd {y : ℝ≥0 → EuclideanSpace ℝ (Fin d)}
    (hr : ∀ t, ContinuousWithinAt y (Set.Ici t) t)
    (hl : ∀ t : ℝ≥0, 0 < t → ∃ a, Tendsto y (𝓝[<] t) (𝓝 a)) (T : ℝ≥0) :
    BddAbove ((fun u => ‖y u‖) '' Set.Iic T) := by
  have hloc : ∀ t : ℝ≥0, ∃ U ∈ 𝓝 t, ∃ C : ℝ, ∀ u ∈ U, ‖y u‖ ≤ C := by
    intro t
    have hR : ∀ᶠ u in 𝓝[Set.Ici t] t, ‖y u‖ < ‖y t‖ + 1 :=
      (continuous_norm.continuousAt.comp_continuousWithinAt (hr t)).eventually
        (Iio_mem_nhds (by simp))
    obtain ⟨a, ha⟩ : ∃ a : EuclideanSpace ℝ (Fin d), ∀ᶠ u in 𝓝[<] t, ‖y u‖ < ‖a‖ + 1 := by
      rcases eq_zero_or_pos t with h0 | h0
      · refine ⟨0, Filter.mem_of_superset self_mem_nhdsWithin (fun u hu => ?_)⟩
        rw [h0] at hu; simp at hu
      · obtain ⟨a, ha⟩ := hl t h0
        exact ⟨a, (ha.norm).eventually (Iio_mem_nhds (lt_add_one _))⟩
    refine ⟨{u | ‖y u‖ < max (‖y t‖ + 1) (‖a‖ + 1)}, ?_, max (‖y t‖ + 1) (‖a‖ + 1),
      fun u hu => le_of_lt hu⟩
    have hR' : {u | ‖y u‖ < max (‖y t‖ + 1) (‖a‖ + 1)} ∈ 𝓝[Set.Ici t] t :=
      Filter.mem_of_superset hR (fun u (hu : ‖y u‖ < _) => show ‖y u‖ < _ from lt_of_lt_of_le hu (le_max_left _ _))
    have hL' : {u | ‖y u‖ < max (‖y t‖ + 1) (‖a‖ + 1)} ∈ 𝓝[<] t :=
      Filter.mem_of_superset ha (fun u (hu : ‖y u‖ < _) => show ‖y u‖ < _ from lt_of_lt_of_le hu (le_max_right _ _))
    rw [← nhdsLT_sup_nhdsGE]
    exact Filter.mem_sup.2 ⟨hL', hR'⟩
  choose U hU C hC using hloc
  obtain ⟨F, -, hF⟩ := (show IsCompact (Set.Iic T) by rw [← Set.Icc_bot]; exact isCompact_Icc).elim_nhds_subcover U (fun t _ => hU t)
  refine ⟨∑ t ∈ F, |C t|, ?_⟩
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨t, htF, hut⟩ := Set.mem_iUnion₂.1 (hF hu)
  calc ‖y u‖ ≤ C t := hC t u hut
    _ ≤ |C t| := le_abs_self _
    _ ≤ ∑ t ∈ F, |C t| := Finset.single_le_sum (fun i _ => abs_nonneg (C i)) htF

end gen


section rc
variable {F : Type*} [NormedAddCommGroup F] [MeasurableSpace F] [BorelSpace F]

lemma measurable_of_rightCont {y : ℝ≥0 → F} (hy : ∀ u, ContinuousWithinAt y (Set.Ici u) u) :
    Measurable y := by
  set g : ℕ → ℝ≥0 → ℝ≥0 := fun m u => (⌈(u : ℝ) * 2 ^ m⌉₊ : ℝ≥0) / 2 ^ m with hg
  have hgm : ∀ m, Measurable (fun u => y (g m u)) := by
    intro m
    have h1 : Measurable (fun u : ℝ≥0 => ⌈(u : ℝ) * 2 ^ m⌉₊) :=
      (measurable_coe_nnreal_real.mul_const _).nat_ceil
    exact (measurable_from_nat (f := fun j : ℕ => y ((j : ℝ≥0) / 2 ^ m))).comp h1
  refine measurable_of_tendsto_metrizable hgm (tendsto_pi_nhds.2 fun u => ?_)
  have hge : ∀ m, u ≤ g m u := by
    intro m
    rw [← NNReal.coe_le_coe, hg]
    simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    rw [le_div_iff₀ (by positivity)]
    exact Nat.le_ceil _
  have hle : ∀ m, (g m u : ℝ) ≤ u + 1 / 2 ^ m := by
    intro m
    rw [hg]
    simp only [NNReal.coe_div, NNReal.coe_natCast, NNReal.coe_pow, NNReal.coe_ofNat]
    rw [div_le_iff₀ (by positivity), add_mul, one_div, inv_mul_cancel₀ (by positivity)]
    exact (Nat.ceil_lt_add_one (by positivity)).le
  have hconv : Tendsto (fun m => g m u) atTop (𝓝[Set.Ici u] u) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall hge⟩
    rw [← NNReal.tendsto_coe]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
      (fun m => NNReal.coe_le_coe.2 (hge m)) hle
    have : Tendsto (fun m : ℕ => (u : ℝ) + 1 / 2 ^ m) atTop (𝓝 (u + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)))
    simpa using this
  exact (hy u).tendsto.comp hconv

end rc

section phi
variable {d : ℕ}

/-- The martingale-problem test functional of a path. -/
noncomputable def genPhi (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (s t : ℝ≥0) (k : ℕ) (q : Fin k → ℝ≥0)
    (h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ)
    (y : ℝ≥0 → EuclideanSpace ℝ (Fin d)) : ℝ :=
  (f (y t) - f (y s) - ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (y u.toNNReal)) *
    ∏ i, h i (y (q i))

lemma genPhi_bound {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Continuous a) (hb : Continuous b)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (s t : ℝ≥0) (k : ℕ) (q : Fin k → ℝ≥0)
    (h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ) :
    ∃ K : ℝ, ∀ y, ‖genPhi a b f s t k q h y‖ ≤ K := by
  obtain ⟨Cf, hCf⟩ := hf.continuous.bounded_above_of_compact_support hfc
  obtain ⟨CG, hCG⟩ := gen_bounded ha hb hf hfc
  refine ⟨(Cf + Cf + CG * |(t : ℝ) - s|) * ∏ i, ‖h i‖, fun y => ?_⟩
  unfold genPhi
  rw [norm_mul, norm_prod]
  refine mul_le_mul ?_ (Finset.prod_le_prod (fun i _ => norm_nonneg _)
    (fun i _ => (h i).norm_coe_le_norm _)) (Finset.prod_nonneg fun i _ => norm_nonneg _)
    (le_trans (norm_nonneg _) (hCf (y t)) |>.trans (by
      have := norm_nonneg (f (y s)); have := hCf (y s)
      have : 0 ≤ CG := le_trans (norm_nonneg _) (hCG 0)
      nlinarith [abs_nonneg ((t : ℝ) - s)]))
  have hI : ‖∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (y u.toNNReal)‖ ≤
      CG * |(t : ℝ) - s| :=
    intervalIntegral.norm_integral_le_of_norm_le_const (fun u _ => hCG _)
  calc ‖f (y t) - f (y s) - ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (y u.toNNReal)‖
      ≤ ‖f (y t)‖ + ‖f (y s)‖ + ‖∫ u in (s : ℝ)..(t : ℝ),
          diffusionMatrixOperator a b f (y u.toNNReal)‖ := norm_sub_le_of_le
            (norm_sub_le _ _) le_rfl
    _ ≤ Cf + Cf + CG * |(t : ℝ) - s| := by linarith [hCf (y t), hCf (y s)]

lemma genPhi_measurable_version {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Continuous a) (hb : Continuous b)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (s t : ℝ≥0) (k : ℕ) (q : Fin k → ℝ≥0)
    (h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ) :
    ∃ Φ : (ℝ≥0 → EuclideanSpace ℝ (Fin d)) → ℝ, Measurable Φ ∧
      ∀ y : ℝ≥0 → EuclideanSpace ℝ (Fin d), (∀ u, ContinuousWithinAt y (Set.Ici u) u) →
        (∀ T : ℝ≥0, BddAbove ((fun u => ‖y u‖) '' Set.Iic T)) →
        Φ y = genPhi a b f s t k q h y := by
  obtain ⟨F, hF, hFeq⟩ := path_integral_measurable (diffusionMatrixOperator a b f)
    (gen_continuous ha hb hf) s t
  refine ⟨fun y => (f (y t) - f (y s) - F y) * ∏ i, h i (y (q i)), ?_, fun y hy hb' => ?_⟩
  · refine Measurable.mul ?_ ?_
    · exact ((hf.continuous.measurable.comp (measurable_pi_apply t)).sub
        (hf.continuous.measurable.comp (measurable_pi_apply s))).sub hF
    · exact Finset.measurable_prod _ fun i _ =>
        (h i).continuous.measurable.comp (measurable_pi_apply _)
  · simp only [genPhi, hFeq y hy hb']

lemma genPhi_continuous_limit {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Continuous a) (hb : Continuous b)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f) (hfc : HasCompactSupport f)
    (s t : ℝ≥0) (hst : s ≤ t) (k : ℕ) (q : Fin k → ℝ≥0)
    (h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ)
    (yn : ℕ → ℝ≥0 → EuclideanSpace ℝ (Fin d)) (y : ℝ≥0 → EuclideanSpace ℝ (Fin d))
    (hyn : ∀ n u, ContinuousWithinAt (yn n) (Set.Ici u) u)
    (hconv : ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ u : ℝ≥0, u ≤ T → ‖yn n u - y u‖ < ε) :
    Tendsto (fun n => genPhi a b f s t k q h (yn n)) atTop (𝓝 (genPhi a b f s t k q h y)) := by
  have hpt : ∀ u, Tendsto (fun n => yn n u) atTop (𝓝 (y u)) := by
    intro u
    rw [tendsto_iff_norm_sub_tendsto_zero, Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hconv u ε hε] with n hn
    simpa using hn u le_rfl
  have hG := gen_continuous ha hb hf
  obtain ⟨CG, hCG⟩ := gen_bounded ha hb hf hfc
  have hI : Tendsto (fun n => ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f
      (yn n u.toNNReal)) atTop
      (𝓝 (∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (y u.toNNReal))) := by
    simp only [intervalIntegral.integral_of_le (NNReal.coe_le_coe.2 hst)]
    refine tendsto_integral_of_dominated_convergence (fun _ => CG) (fun n => ?_)
      (integrable_const _) (fun n => ae_of_all _ fun u => hCG _) (ae_of_all _ fun u => ?_)
    · exact (hG.measurable.comp ((measurable_of_rightCont (hyn n)).comp
        measurable_real_toNNReal)).aestronglyMeasurable
    · exact (hG.tendsto _).comp (hpt _)
  unfold genPhi
  refine Tendsto.mul (((hf.continuous.tendsto _).comp (hpt t)).sub
    ((hf.continuous.tendsto _).comp (hpt s)) |>.sub hI) ?_
  exact tendsto_finsetProd _ fun i _ => ((h i).continuous.tendsto _).comp (hpt (q i))

lemma genPhi_congr {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {s t : ℝ≥0} (hst : s ≤ t) {k : ℕ} {q : Fin k → ℝ≥0}
    (hq : ∀ i, q i ≤ s)
    (h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ)
    {y y' : ℝ≥0 → EuclideanSpace ℝ (Fin d)} (hyy : ∀ u, u ≤ t → y u = y' u) :
    genPhi a b f s t k q h y = genPhi a b f s t k q h y' := by
  unfold genPhi
  rw [hyy t le_rfl, hyy s hst]
  have hI : ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (y u.toNNReal) =
      ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (y' u.toNNReal) := by
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    have hu' : u ≤ t := by
      rw [Set.uIcc_of_le (NNReal.coe_le_coe.2 hst)] at hu; exact hu.2
    show diffusionMatrixOperator a b f (y u.toNNReal) = diffusionMatrixOperator a b f (y' u.toNNReal)
    rw [hyy]
    rw [← NNReal.coe_le_coe, Real.coe_toNNReal']
    exact max_le hu' t.2
  have hP : ∏ i, h i (y (q i)) = ∏ i, h i (y' (q i)) :=
    Finset.prod_congr rfl (fun i _ => by rw [hyy (q i) ((hq i).trans hst)])
  rw [hI, hP]

end phi

end EthierKurtz.M1aux

namespace EthierKurtz.M1aux
section transfer
variable {d : ℕ}

lemma cpath_right {x : CPath d} : ∀ u, ContinuousWithinAt x.val (Set.Ici u) u :=
  fun _ => x.prop.continuousAt.continuousWithinAt

lemma cpath_bdd (x : CPath d) : ∀ T : ℝ≥0, BddAbove ((fun u => ‖x.val u‖) '' Set.Iic T) :=
  fun T => cadlag_bdd cpath_right (fun t _ => ⟨x.val t, x.prop.continuousAt.tendsto.mono_left
    nhdsWithin_le_nhds⟩) T

lemma integral_genPhi_map {Λ : Type*} [MeasurableSpace Λ] (Q : Measure Λ)
    (π : Λ → CPath d) (hπ : Measurable π)
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Continuous a) (hb : Continuous b)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContDiff ℝ ∞ f)
    (s t : ℝ≥0) (k : ℕ) (q : Fin k → ℝ≥0)
    (h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ) :
    ∫ x, genPhi a b f s t k q h x.val ∂(Measure.map π Q) =
      ∫ z, genPhi a b f s t k q h (π z).val ∂Q := by
  obtain ⟨Φ, hΦ, hΦeq⟩ := genPhi_measurable_version ha hb hf s t k q h
  have heq : ∀ x : CPath d, genPhi a b f s t k q h x.val = Φ x.val :=
    fun x => (hΦeq x.val cpath_right (cpath_bdd x)).symm
  simp_rw [heq]
  exact integral_map hπ.aemeasurable (hΦ.comp measurable_subtype_coe).aestronglyMeasurable

lemma isCDL_of_map {Λ : Type*} [MeasurableSpace Λ] (Q : Measure Λ) [IsProbabilityMeasure Q]
    (π : Λ → CPath d) (hπ : Measurable π)
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Continuous a) (hb : Continuous b) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (L : Measure (CPath d)) (hL : IsContinuousDiffusionLaw a b ν L (fun t x => x.val t))
    (hmap : Measure.map π Q = L) :
    IsContinuousDiffusionLaw a b ν Q (fun t z => (π z).val t) := by
  refine isContinuousDiffusionLaw_of_bcf_tests a b ha hb ν Q _
    (fun t => (measurable_pi_apply t).comp (measurable_subtype_coe.comp hπ))
    (fun w => (π w).prop) ?_ ?_
  · rw [← hL.2.2.1, ← hmap]
    exact (Measure.map_map (g := fun x : CPath d => x.val 0)
      ((measurable_pi_apply 0).comp measurable_subtype_coe) hπ).symm
  · intro f hf hfc s t hst k q hq h
    have := integral_genPhi_map Q π hπ ha hb hf s t k q h
    rw [hmap] at this
    have h2 := hL.2.2.2 f hf hfc s t hst k q hq (fun i => h i)
      (fun i => ⟨(h i).continuous.measurable, ‖h i‖, fun x => (h i).norm_coe_le_norm x⟩)
    unfold genPhi at this
    rw [← this]; exact h2

lemma isCDL_map {Λ : Type*} [MeasurableSpace Λ] (Q : Measure Λ) [IsProbabilityMeasure Q]
    (π : Λ → CPath d) (hπ : Measurable π)
    {a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ}
    {b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (ha : Continuous a) (hb : Continuous b) (ν : Measure (EuclideanSpace ℝ (Fin d)))
    (hQ : IsContinuousDiffusionLaw a b ν Q (fun t z => (π z).val t)) :
    IsContinuousDiffusionLaw a b ν (Measure.map π Q) (fun t x => x.val t) := by
  have : IsProbabilityMeasure (Measure.map π Q) := Measure.isProbabilityMeasure_map hπ.aemeasurable
  refine isContinuousDiffusionLaw_of_bcf_tests a b ha hb ν _ _
    (fun t => (measurable_pi_apply t).comp measurable_subtype_coe)
    (fun x => x.prop) ?_ ?_
  · rw [← hQ.2.2.1]
    exact Measure.map_map (g := fun x : CPath d => x.val 0)
      ((measurable_pi_apply 0).comp measurable_subtype_coe) hπ
  · intro f hf hfc s t hst k q hq h
    have := integral_genPhi_map Q π hπ ha hb hf s t k q h
    have h2 := hQ.2.2.2 f hf hfc s t hst k q hq (fun i => h i)
      (fun i => ⟨(h i).continuous.measurable, ‖h i‖, fun x => (h i).norm_coe_le_norm x⟩)
    unfold genPhi at this
    rw [this]; exact h2

end transfer
end EthierKurtz.M1aux

open EthierKurtz EthierKurtz.M1aux

theorem solution
    {Ω : ℕ → Type*} [mΩ : ∀ n, MeasurableSpace (Ω n)] {d : ℕ}
    (a : EuclideanSpace ℝ (Fin d) → Matrix (Fin d) (Fin d) ℝ)
    (b : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (ha : Continuous a) (hb : Continuous b)
    (hwellposed : ∀ ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)),
      ∃! Q : ProbabilityMeasure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x},
        IsContinuousDiffusionLaw a b ν
          (Q : Measure {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x})
          (fun t (x : {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x}) => x.val t))
    (P : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (P n)]
    (X : ∀ n, ℝ≥0 → Ω n → EuclideanSpace ℝ (Fin d))
    (hXmeas : ∀ n t, Measurable (X n t))
    (hXpath : ∀ n, HasCadlagPaths (X n))
    (hmod : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, ∀ ε η : ℝ, 0 < ε → 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
        P n {w | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
          ε ≤ ‖stoppedProcess (X n) (diffusionExit (X n) r) s w -
            stoppedProcess (X n) (diffusionExit (X n) r) t w‖} ≤ ENNReal.ofReal η)
    (hgen : ∀ r : ℝ, 0 < r → ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ f →
      tsupport f ⊆ Metric.ball 0 r →
      ∀ s t : ℝ≥0, s ≤ t → ∀ (k : ℕ) (q : Fin k → ℝ≥0), (∀ i, q i ≤ s) →
      ∀ h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      Tendsto (fun n => ∫ w,
        (f (stoppedProcess (X n) (diffusionExit (X n) r) t w) -
          f (stoppedProcess (X n) (diffusionExit (X n) r) s w) -
          ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f
            (stoppedProcess (X n) (diffusionExit (X n) r) u.toNNReal w)) *
        ∏ i, h i (stoppedProcess (X n) (diffusionExit (X n) r) (q i) w) ∂P n)
        atTop (𝓝 0))
    (ν : ProbabilityMeasure (EuclideanSpace ℝ (Fin d)))
    (hinitial : ∀ f : BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      Tendsto (fun n => ∫ w, f (X n 0 w) ∂P n) atTop (𝓝 (∫ x, f x ∂ν))) :
    ∃ Q : Measure
      ({x : ℝ≥0 → EuclideanSpace ℝ (Fin d) // Continuous x} ×
        (ℕ → {x : ℝ≥0 → EuclideanSpace ℝ (Fin d) //
          (∀ t, ContinuousWithinAt x (Set.Ici t) t) ∧
          ∀ t : ℝ≥0, 0 < t → ∃ v, Tendsto x (𝓝[<] t) (𝓝 v)})),
      IsProbabilityMeasure Q ∧
      (∀ n, Measure.map (fun z => (z.2 n).val) Q =
        Measure.map (fun w t => X n t w) (P n)) ∧
      IsContinuousDiffusionLaw a b ν Q (fun t z => z.1.val t) ∧
      (∀ᵐ z ∂Q, ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T → ‖(z.2 n).val t - z.1.val t‖ < ε) := by
  classical
  obtain ⟨Qν, hQν, hQνuniq⟩ := hwellposed ν
  have hXr : ∀ r n, (∀ t, Measurable (stoppedProcess (X n) (diffusionExit (X n) r) t)) ∧
      HasCadlagPaths (stoppedProcess (X n) (diffusionExit (X n) r)) :=
    fun r n => diffusionExit_stopped_cadlag (X n) (hXmeas n) (hXpath n) r
  have hXr0 : ∀ r n w, stoppedProcess (X n) (diffusionExit (X n) r) 0 w = X n 0 w :=
    fun r n w => stoppedProcess_eq_of_le (by simp)
  have h0 := initial_tight P (fun n => X n 0) (fun n => hXmeas n 0) ν hinitial
  have hBr : ∀ r : ℝ, 0 < r → ∀ T : ℝ≥0, ∀ η : ℝ, 0 < η → ∃ R : ℝ, ∀ᶠ n in atTop,
      P n {w | ∃ t, t ≤ T ∧ R < ‖stoppedProcess (X n) (diffusionExit (X n) r) t w‖} ≤
        ENNReal.ofReal η := by
    intro r hr T η hη
    refine compact_containment_of_modulus P (fun n => stoppedProcess (X n) (diffusionExit (X n) r))
      ?_ (hmod r hr) T η hη
    simpa only [hXr0] using h0
  -- STEP: non-explosion
  have hnonexp : ∀ T : ℝ≥0, ∀ η : ℝ, 0 < η → ∃ R : ℝ, ∀ᶠ n in atTop,
      P n {w | ∃ t, t ≤ T ∧ R < ‖X n t w‖} ≤ ENNReal.ofReal η := by
    intro T η hη
    obtain ⟨r', hr'0, hr'⟩ : ∃ r' : ℝ, 0 ≤ r' ∧ (Qν : Measure (CPath d))
        {x | x.val ∈ evGt (fun x => ‖x‖) r' T} < ENNReal.ofReal η := by
      have hanti : Antitone (fun m : ℕ => {x : CPath d | x.val ∈ evGt (fun x => ‖x‖) (m : ℝ) T}) := by
        intro i j hij x hx
        simp only [Set.mem_ofPred_eq, mem_evGt_iff cpath_right continuous_norm] at hx ⊢
        obtain ⟨t, ht, h⟩ := hx
        exact ⟨t, ht, lt_of_le_of_lt (by exact_mod_cast hij) h⟩
      have hinter : (⋂ m : ℕ, {x : CPath d | x.val ∈ evGt (fun x => ‖x‖) (m : ℝ) T}) = ∅ := by
        ext x
        simp only [Set.mem_iInter, Set.mem_ofPred_eq, mem_evGt_iff cpath_right continuous_norm,
          Set.mem_empty_iff_false, iff_false, not_forall, not_exists, not_and, not_lt]
        obtain ⟨B, hB⟩ := cpath_bdd x T
        obtain ⟨m, hm⟩ := exists_nat_ge B
        exact ⟨m, fun t ht => (hB ⟨t, ht, rfl⟩).trans hm⟩
      have htend := tendsto_measure_iInter_atTop (μ := (Qν : Measure (CPath d)))
        (fun m => ((measurableSet_evGt continuous_norm _ T).preimage
          measurable_subtype_coe).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
      have hinter' : (⋂ n : ℕ, Subtype.val ⁻¹' evGt (fun x => ‖x‖) (n : ℝ) T :
          Set (CPath d)) = ∅ := hinter
      rw [hinter', measure_empty] at htend
      obtain ⟨m, hm⟩ := (htend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.2 hη))).exists
      exact ⟨m, m.cast_nonneg, hm⟩
    refine ⟨r' + 1 / 2, ?_⟩
    by_contra hcon
    rw [Filter.not_eventually] at hcon
    obtain ⟨φ, hφ, hφP⟩ := extraction_of_frequently_atTop (hcon.mono fun n hn => not_le.1 hn)
    set r := r' + 1 with hrdef
    set c := r' + 1 / 2 with hcdef
    have hr : 0 < r := by linarith
    have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
    obtain ⟨ψ, hψ, Q, hQprob, hQlaw, hQconv⟩ := cadlag_subsequence_coupling
      (fun n => P (φ n)) (fun n => stoppedProcess (X (φ n)) (diffusionExit (X (φ n)) r))
      (fun n => (hXr r (φ n)).1) (fun n => (hXr r (φ n)).2)
      (fun T' η' hη' => let ⟨R, hR⟩ := hBr r hr T' η' hη'; ⟨R, hφt.eventually hR⟩)
      (fun T' ε' η' hε' hη' => let ⟨δ, hδ, h⟩ := hmod r hr T' ε' η' hε' hη';
        ⟨δ, hδ, hφt.eventually h⟩)
    have := hQprob
    have hsub : Tendsto (fun n => φ (ψ n)) atTop atTop := hφt.comp hψ.tendsto_atTop
    have hloc : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ f →
        tsupport f ⊆ Metric.ball 0 r →
        ∀ s t : ℝ≥0, s ≤ t → ∀ (k : ℕ) (q : Fin k → ℝ≥0), (∀ i, q i ≤ s) →
        ∀ h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
        ∫ z, (f (z.1.val t) - f (z.1.val s) -
            ∫ u in (s : ℝ)..(t : ℝ), diffusionMatrixOperator a b f (z.1.val u.toNNReal)) *
          ∏ i, h i (z.1.val (q i)) ∂Q = 0 := by
      intro f hf hfsupp s t hst k q hq h
      have hfc : HasCompactSupport f :=
        Metric.isCompact_of_isClosed_isBounded (isClosed_tsupport f)
          (Metric.isBounded_ball.subset hfsupp)
      exact coupled_generator_identity_limit (fun n => P (φ (ψ n))) a b ha hb
        (fun n => stoppedProcess (X (φ (ψ n))) (diffusionExit (X (φ (ψ n))) r))
        (fun n => (hXr r _).1) (fun n => (hXr r _).2) Q hQlaw hQconv f hf hfc s t hst k q h
        ((hgen r hr f hf hfsupp s t hst k q hq h).comp hsub)
    have hinit0 : Measure.map (fun z => z.1.val 0) Q = ν := by
      refine coupling_initial_law (fun n => P (φ (ψ n)))
        (fun n => stoppedProcess (X (φ (ψ n))) (diffusionExit (X (φ (ψ n))) r))
        (fun n => (hXr r _).1) Q hQlaw hQconv ν (fun f => ?_)
      have := (hinitial f).comp hsub
      simp only [Function.comp_def] at this
      simpa only [hXr0] using this
    have hD := localized_diffusion_exit_prob a b ha hb hwellposed ν Q (fun t z => z.1.val t)
      (fun t => (measurable_pi_apply t).comp measurable_fst_val) (fun z => z.1.prop) hinit0 r
      hloc Qν hQν c (by linarith) T
    set E : ℕ → Set (CPath d × (ℕ → DPath d)) :=
      fun n => {z | (z.2 n).val ∈ evGt (fun x => ‖x‖) c T} with hEdef
    have hEm : ∀ n, MeasurableSet (E n) := fun n =>
      (measurableSet_evGt continuous_norm c T).preimage (measurable_snd_val n)
    have hEbig : ∀ n, ENNReal.ofReal η ≤ Q (E n) := by
      intro n
      rw [hEdef, measure_path_transfer n _ (hXr r (φ (ψ n))).1 (hQlaw n) _
        (measurableSet_evGt continuous_norm c T)]
      refine le_trans (hφP (ψ n)).le (measure_mono ?_)
      rintro w ⟨t, htT, ht⟩
      rw [Set.mem_ofPred_eq, mem_evGt_iff ((hXr r _).2 w).1 continuous_norm]
      by_contra hcon'
      push Not at hcon'
      have hlt := lt_exit_of_stopped_le (X _) w (hXpath _ w).1 (hXpath _ w).2
        (show c < r by linarith) hcon'
      have := hcon' t htT
      rw [stopped_eq_of_lt_exit (X _) w hlt htT] at this
      linarith
    have hlimsup : ENNReal.ofReal η ≤ Q (⋂ N, ⋃ n ≥ N, E n) := by
      have hanti : Antitone (fun N => ⋃ n ≥ N, E n) := fun i j hij =>
        Set.biUnion_mono (fun n hn => le_trans hij hn) (fun _ _ => le_rfl)
      have htend := tendsto_measure_iInter_atTop (μ := Q)
        (fun N => (MeasurableSet.biUnion (Set.to_countable _) fun n _ => hEm n).nullMeasurableSet)
        hanti ⟨0, measure_ne_top _ _⟩
      refine ge_of_tendsto htend (Eventually.of_forall fun N => ?_)
      exact le_trans (hEbig N) (measure_mono (Set.subset_biUnion_of_mem (le_refl N)))
    have hsubset : (⋂ N, ⋃ n ≥ N, E n) ⊆ {z | ∃ t, t ≤ T ∧ c ≤ ‖z.1.val t‖} ∪
        {z | ¬ (∀ T' : ℝ≥0, ∀ ε : ℝ, 0 < ε →
          ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T' → ‖(z.2 n).val t - z.1.val t‖ < ε)} := by
      intro z hz
      by_cases hgood : ∀ T' : ℝ≥0, ∀ ε : ℝ, 0 < ε →
          ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T' → ‖(z.2 n).val t - z.1.val t‖ < ε
      swap
      · exact Or.inr hgood
      left
      by_contra hno
      simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hno
      obtain ⟨t0, ht0, hmax⟩ := (show IsCompact (Set.Iic T) by
          rw [← Set.Icc_bot]; exact isCompact_Icc).exists_isMaxOn
        Set.nonempty_Iic (continuous_norm.comp z.1.prop).continuousOn
      have hMc : ‖z.1.val t0‖ < c := hno t0 ht0
      obtain ⟨N, hN⟩ := (hgood T (c - ‖z.1.val t0‖) (by linarith)).exists_forall_of_atTop
      obtain ⟨n, hn, hzn⟩ := Set.mem_iUnion₂.1 (Set.mem_iInter.1 hz N)
      simp only [hEdef, Set.mem_ofPred_eq] at hzn
      rw [mem_evGt_iff (z.2 n).prop.1 continuous_norm] at hzn
      obtain ⟨t, htT, ht⟩ := hzn
      have h1 := hN n hn t htT
      have h2 : ‖z.1.val t‖ ≤ ‖z.1.val t0‖ := hmax htT
      have h3 := norm_le_norm_add_norm_sub' ((z.2 n).val t) (z.1.val t)
      have h4 : ‖(z.2 n).val t‖ ≤ ‖z.1.val t‖ + ‖(z.2 n).val t - z.1.val t‖ := by
        have := norm_add_le (z.1.val t) ((z.2 n).val t - z.1.val t)
        simpa using this
      linarith
    have hnull := ae_iff.1 hQconv
    have hfinal : ENNReal.ofReal η ≤ (Qν : Measure (CPath d))
        {x | x.val ∈ evGt (fun x => ‖x‖) r' T} :=
      calc ENNReal.ofReal η ≤ Q (⋂ N, ⋃ n ≥ N, E n) := hlimsup
        _ ≤ Q ({z | ∃ t, t ≤ T ∧ c ≤ ‖z.1.val t‖} ∪ {z | ¬ (∀ T' : ℝ≥0, ∀ ε : ℝ, 0 < ε →
          ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T' → ‖(z.2 n).val t - z.1.val t‖ < ε)}) :=
            measure_mono hsubset
        _ ≤ Q {z | ∃ t, t ≤ T ∧ c ≤ ‖z.1.val t‖} + Q {z | ¬ (∀ T' : ℝ≥0, ∀ ε : ℝ, 0 < ε →
          ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T' → ‖(z.2 n).val t - z.1.val t‖ < ε)} :=
            measure_union_le _ _
        _ = Q {z | ∃ t, t ≤ T ∧ c ≤ ‖z.1.val t‖} := by rw [hnull, add_zero]
        _ = (Qν : Measure (CPath d)) {x | ∃ t, t ≤ T ∧ c ≤ ‖x.val t‖} := hD
        _ ≤ (Qν : Measure (CPath d)) {x | x.val ∈ evGt (fun x => ‖x‖) r' T} := by
            refine measure_mono (fun x hx => ?_)
            obtain ⟨t, ht, hc⟩ := hx
            rw [Set.mem_ofPred_eq, mem_evGt_iff cpath_right continuous_norm]
            exact ⟨t, ht, by linarith⟩
    exact absurd hr' (not_lt.2 hfinal)
  -- STEP: unstopped tightness
  have hmodX : ∀ T : ℝ≥0, ∀ ε η : ℝ, 0 < ε → 0 < η →
      ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ n in atTop,
        P n {w | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
          ε ≤ ‖X n s w - X n t w‖} ≤ ENNReal.ofReal η := by
    intro T ε η hε hη
    obtain ⟨R, hR⟩ := hnonexp T (η / 2) (by linarith)
    obtain ⟨δ, hδ, hδ'⟩ := hmod (max R 0 + 1) (by positivity) T ε (η / 2) hε (by linarith)
    refine ⟨δ, hδ, ?_⟩
    filter_upwards [hR, hδ'] with n h1 h2
    calc P n {w | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧ ε ≤ ‖X n s w - X n t w‖}
        ≤ P n ({w | ∃ s t : ℝ≥0, s ≤ T ∧ t ≤ T ∧ dist s t ≤ δ ∧
            ε ≤ ‖stoppedProcess (X n) (diffusionExit (X n) (max R 0 + 1)) s w -
              stoppedProcess (X n) (diffusionExit (X n) (max R 0 + 1)) t w‖} ∪
            {w | ∃ t, t ≤ T ∧ R < ‖X n t w‖}) := by
          apply measure_mono
          rintro w ⟨s, t, hs, ht, hd, hε'⟩
          by_cases hw : ∃ t, t ≤ T ∧ R < ‖X n t w‖
          · exact Or.inr hw
          · left
            push Not at hw
            have hlt := lt_exit_of_le (X n) w ((hXpath n w).1) ((hXpath n w).2)
              (show R < max R 0 + 1 by linarith [le_max_left R 0]) hw
            refine ⟨s, t, hs, ht, hd, ?_⟩
            rw [stopped_eq_of_lt_exit (X n) w hlt hs, stopped_eq_of_lt_exit (X n) w hlt ht]
            exact hε'
      _ ≤ _ := measure_union_le _ _
      _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add h2 h1
      _ = ENNReal.ofReal η := by
          rw [← ENNReal.ofReal_add (by linarith) (by linarith)]; ring_nf
  -- STEP: generator identity for the unstopped processes
  have hgenX : ∀ f : EuclideanSpace ℝ (Fin d) → ℝ, ContDiff ℝ ∞ f → HasCompactSupport f →
      ∀ s t : ℝ≥0, s ≤ t → ∀ (k : ℕ) (q : Fin k → ℝ≥0), (∀ i, q i ≤ s) →
      ∀ h : Fin k → BoundedContinuousFunction (EuclideanSpace ℝ (Fin d)) ℝ,
      Tendsto (fun n => ∫ w, genPhi a b f s t k q h (fun u => X n u w) ∂P n) atTop (𝓝 0) := by
    intro f hf hfc s t hst k q hq h
    obtain ⟨K, hK⟩ := genPhi_bound ha hb hf hfc s t k q h
    obtain ⟨Φm, hΦm, hΦeq⟩ := genPhi_measurable_version ha hb hf s t k q h
    obtain ⟨R0, hR0⟩ : ∃ R0 : ℝ, tsupport f ⊆ Metric.ball 0 R0 :=
      hfc.isBounded.subset_ball 0
    have hint : ∀ (Y : ∀ n, ℝ≥0 → Ω n → EuclideanSpace ℝ (Fin d)),
        (∀ n t, Measurable (Y n t)) → (∀ n, HasCadlagPaths (Y n)) → ∀ n,
        Integrable (fun w => genPhi a b f s t k q h (fun u => Y n u w)) (P n) := by
      intro Y hYm hYp n
      have hmeasY : Measurable (fun w => genPhi a b f s t k q h (fun u => Y n u w)) := by
        have : (fun w => genPhi a b f s t k q h (fun u => Y n u w)) =
            fun w => Φm (fun u => Y n u w) := by
          funext w
          exact (hΦeq _ (hYp n w).1 (cadlag_bdd (hYp n w).1 (hYp n w).2)).symm
        rw [this]; exact hΦm.comp (measurable_pi_lambda _ (hYm n))
      exact Integrable.mono' (integrable_const K) hmeasY.aestronglyMeasurable
        (ae_of_all _ fun w => hK _)
    rw [Metric.tendsto_nhds]
    intro ε hε
    set η := ε / (4 * (|K| + 1)) with hη
    have hηpos : 0 < η := by positivity
    obtain ⟨R, hR⟩ := hnonexp t η hηpos
    set r := max (max R R0) 0 + 1 with hrdef
    have hr : 0 < r := by positivity
    have hRr : R < r := by
      have := le_max_left R R0; have := le_max_left (max R R0) 0; linarith
    have hR0r : R0 ≤ r := by
      have := le_max_right R R0; have := le_max_left (max R R0) 0; linarith
    have hsupp : tsupport f ⊆ Metric.ball 0 r := hR0.trans (Metric.ball_subset_ball hR0r)
    have hlim := hgen r hr f hf hsupp s t hst k q hq h
    filter_upwards [hR, Metric.tendsto_nhds.1 hlim (ε / 2) (by linarith)] with n h1 h2
    set A := {w | ∃ u, u ≤ t ∧ R < ‖X n u w‖} with hA
    have hAm : MeasurableSet A := by
      have : A = (fun w u => X n u w) ⁻¹' evGt (fun x => ‖x‖) R t := by
        ext w
        simp only [hA, Set.mem_ofPred_eq, Set.mem_preimage]
        rw [mem_evGt_iff (hXpath n w).1 continuous_norm]
      rw [this]
      exact (measurableSet_evGt continuous_norm R t).preimage (measurable_pi_lambda _ (hXmeas n))
    have hAη : (P n).real A ≤ η := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal hηpos.le h1
    have hpt : ∀ w, ‖genPhi a b f s t k q h (fun u => X n u w) -
        genPhi a b f s t k q h (fun u => stoppedProcess (X n) (diffusionExit (X n) r) u w)‖ ≤
        Set.indicator A (fun _ => 2 * |K|) w := by
      intro w
      by_cases hw : w ∈ A
      · rw [Set.indicator_of_mem hw]
        calc _ ≤ ‖genPhi a b f s t k q h (fun u => X n u w)‖ +
              ‖genPhi a b f s t k q h
                (fun u => stoppedProcess (X n) (diffusionExit (X n) r) u w)‖ := norm_sub_le _ _
          _ ≤ K + K := add_le_add (hK _) (hK _)
          _ ≤ 2 * |K| := by linarith [le_abs_self K]
      · rw [Set.indicator_of_notMem hw]
        have hw' : ∀ u, u ≤ t → ‖X n u w‖ ≤ R := by
          intro u hu; by_contra hc; exact hw ⟨u, hu, not_le.1 hc⟩
        have hlt := lt_exit_of_le (X n) w ((hXpath n w).1) ((hXpath n w).2) hRr hw'
        rw [genPhi_congr hst hq h (fun u hu => (stopped_eq_of_lt_exit (X n) w hlt hu).symm)]
        simp
    have hI1 := hint X hXmeas hXpath n
    have hI2 := hint (fun n => stoppedProcess (X n) (diffusionExit (X n) r))
      (fun n => (hXr r n).1) (fun n => (hXr r n).2) n
    have hdiff : ‖∫ w, genPhi a b f s t k q h (fun u => X n u w) ∂P n -
        ∫ w, genPhi a b f s t k q h
          (fun u => stoppedProcess (X n) (diffusionExit (X n) r) u w) ∂P n‖ ≤ 2 * |K| * η := by
      rw [← integral_sub hI1 hI2]
      calc _ ≤ ∫ w, Set.indicator A (fun _ => 2 * |K|) w ∂P n :=
            norm_integral_le_of_norm_le ((integrable_const _).indicator hAm) (ae_of_all _ hpt)
        _ = 2 * |K| * (P n).real A := by
            rw [integral_indicator hAm, setIntegral_const, smul_eq_mul, mul_comm]
        _ ≤ 2 * |K| * η := mul_le_mul_of_nonneg_left hAη (by positivity)
    have h2' : ‖∫ w, genPhi a b f s t k q h
        (fun u => stoppedProcess (X n) (diffusionExit (X n) r) u w) ∂P n‖ < ε / 2 := by
      have := h2; rw [dist_zero_right] at this; exact this
    rw [dist_zero_right]
    have hKη : 2 * |K| * η ≤ ε / 2 := by
      rw [hη]
      have h4 : 0 < 4 * (|K| + 1) := by positivity
      rw [show 2 * |K| * (ε / (4 * (|K| + 1))) = ε / 2 * (|K| / (|K| + 1)) by
        field_simp; ring]
      have : |K| / (|K| + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith
    calc _ ≤ ‖∫ w, genPhi a b f s t k q h (fun u => X n u w) ∂P n -
          ∫ w, genPhi a b f s t k q h
            (fun u => stoppedProcess (X n) (diffusionExit (X n) r) u w) ∂P n‖ +
          ‖∫ w, genPhi a b f s t k q h
            (fun u => stoppedProcess (X n) (diffusionExit (X n) r) u w) ∂P n‖ :=
          norm_le_norm_sub_add _ _
      _ < ε := by linarith
  -- STEP: identification of subsequential limits
  have hident : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ ψ : ℕ → ℕ, StrictMono ψ ∧
      ∃ Q : Measure (CPath d × (ℕ → DPath d)), IsProbabilityMeasure Q ∧
      (∀ n, Measure.map (fun z => (z.2 n).val) Q =
        Measure.map (fun w t => X (ns (ψ n)) t w) (P (ns (ψ n)))) ∧
      (∀ᵐ z ∂Q, ∀ T : ℝ≥0, ∀ ε : ℝ, 0 < ε →
        ∀ᶠ n in atTop, ∀ t : ℝ≥0, t ≤ T → ‖(z.2 n).val t - z.1.val t‖ < ε) ∧
      Measure.map (fun z => z.1) Q = (Qν : Measure (CPath d)) := by
    intro ns hns
    obtain ⟨ψ, hψ, Q, hQprob, hQlaw, hQconv⟩ := cadlag_subsequence_coupling
      (fun n => P (ns n)) (fun n => X (ns n)) (fun n => hXmeas (ns n)) (fun n => hXpath (ns n))
      (fun T η hη => let ⟨R, hR⟩ := hnonexp T η hη; ⟨R, hns.eventually hR⟩)
      (fun T ε η hε hη => let ⟨δ, hδ, h⟩ := hmodX T ε η hε hη; ⟨δ, hδ, hns.eventually h⟩)
    have := hQprob
    refine ⟨ψ, hψ, Q, hQprob, hQlaw, hQconv, ?_⟩
    have hsub : Tendsto (fun n => ns (ψ n)) atTop atTop := hns.comp hψ.tendsto_atTop
    have hcdl : IsContinuousDiffusionLaw a b ν Q (fun t z => z.1.val t) := by
      refine isContinuousDiffusionLaw_of_bcf_tests a b ha hb ν Q _
        (fun t => (measurable_pi_apply t).comp measurable_fst_val) (fun z => z.1.prop) ?_ ?_
      · exact coupling_initial_law (fun n => P (ns (ψ n))) (fun n => X (ns (ψ n)))
          (fun n => hXmeas _) Q hQlaw hQconv ν (fun f => (hinitial f).comp hsub)
      · intro f hf hfc s t hst k q hq h
        exact coupled_generator_identity_limit (fun n => P (ns (ψ n))) a b ha hb
          (fun n => X (ns (ψ n))) (fun n => hXmeas _) (fun n => hXpath _) Q hQlaw hQconv
          f hf hfc s t hst k q h ((hgenX f hf hfc s t hst k q hq h).comp hsub)
    have hmapcdl := isCDL_map Q (fun z => z.1) measurable_fst ha hb ν hcdl
    have := hQνuniq ⟨Measure.map (fun z : CPath d × (ℕ → DPath d) => z.1) Q,
      Measure.isProbabilityMeasure_map measurable_fst.aemeasurable⟩ hmapcdl
    rw [← this]; rfl
  -- STEP: finite-dimensional convergence
  have hfdd : ∀ (m : ℕ) (τ : Fin m → ℝ≥0),
      TendstoInDistribution (fun n w i => X n (τ i) w) atTop
        (fun (x : CPath d) i => x.val (τ i)) P (Qν : Measure (CPath d)) := by
    intro m τ
    have hmeasn : ∀ n, Measurable (fun w i => X n (τ i) w) :=
      fun n => measurable_pi_lambda _ fun i => hXmeas n (τ i)
    have hev : Measurable (fun (y : ℝ≥0 → EuclideanSpace ℝ (Fin d)) i => y (τ i)) :=
      measurable_pi_lambda _ fun i => measurable_pi_apply _
    have hmeasL : Measurable (fun (x : CPath d) i => x.val (τ i)) :=
      hev.comp measurable_subtype_coe
    refine ⟨fun n => (hmeasn n).aemeasurable, hmeasL.aemeasurable, ?_⟩
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 ?_
    intro g
    simp only [ProbabilityMeasure.coe_mk]
    rw [integral_map hmeasL.aemeasurable g.continuous.aestronglyMeasurable]
    have hn : ∀ n, ∫ v, g v ∂(Measure.map (fun w i => X n (τ i) w) (P n)) =
        ∫ w, g (fun i => X n (τ i) w) ∂P n := fun n =>
      integral_map (hmeasn n).aemeasurable g.continuous.aestronglyMeasurable
    simp_rw [hn]
    refine tendsto_of_subseq_tendsto (fun ns hns => ?_)
    obtain ⟨ψ, hψ, Q, hQ, hlaw, hconv, hmap⟩ := hident ns hns
    refine ⟨ψ, ?_⟩
    have h1 : ∀ k, ∫ w, g (fun i => X (ns (ψ k)) (τ i) w) ∂P (ns (ψ k)) =
        ∫ z, g (fun i => (z.2 k).val (τ i)) ∂Q := fun k =>
      (integral_path_transfer k _ (hXmeas _) (hlaw k) (fun y => g (fun i => y (τ i)))
        (g.continuous.measurable.comp hev)).symm
    have h2 : ∫ x : CPath d, g (fun i => x.val (τ i)) ∂(Qν : Measure (CPath d)) =
        ∫ z, g (fun i => z.1.val (τ i)) ∂Q := by
      rw [← hmap]
      exact integral_map (f := fun x : CPath d => g (fun i => x.val (τ i)))
        measurable_fst.aemeasurable (g.continuous.measurable.comp hmeasL).aestronglyMeasurable
    simp only [h1, h2]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖) (fun k => ?_)
      (integrable_const _) (fun k => ae_of_all _ (fun z => g.norm_coe_le_norm _)) ?_
    · exact (g.continuous.measurable.comp (hev.comp (measurable_snd_val k))).aestronglyMeasurable
    · filter_upwards [conv_pointwise hconv] with z hz
      exact (g.continuous.tendsto _).comp (tendsto_pi_nhds.2 fun i => hz (τ i))
  -- STEP: assemble
  obtain ⟨Q, hQprob, hQlaw, hQmap, hQconv⟩ :=
    cadlag_coupling_of_fdd_and_modulus P X hXmeas hXpath Qν hfdd hmodX
  refine ⟨Q, hQprob, hQlaw, ?_, hQconv⟩
  exact isCDL_of_map Q (fun z => z.1) measurable_fst ha hb ν Qν hQν hQmap
