-- Prove2me | solution 1 for UnstructuredDemand.case1_lm_parameter_distance_v2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:47:23.674367+00:00
-- url     : https://prove2.me/submissions/88a9eb50-aa0a-47ee-9f3e-e692c3c5cc78

import Definitions.hex_b6.hex_a0.Def_UnstructuredDemand_Case2
import Definitions.hex_c4.hex_7d.Def_UnstructuredDemand_Case1_v2
import Theorems.hex_3f.hex_23.Thm_UnstructuredDemand_local_ulln
import Theorems.hex_9c.hex_92.Thm_UnstructuredDemand_matrixSqrt_continuity
import Theorems.hex_73.hex_18.Thm_UnstructuredDemand_case1_micro_asymptotics

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false

open MeasureTheory Filter Topology
open scoped ENNReal

namespace UnstructuredDemand.P2K

lemma tendsto_zero_of_ofReal {f : ℕ → ℝ≥0∞}
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, f n ≤ ENNReal.ofReal η) : Tendsto f atTop (𝓝 0) := by
  rw [ENNReal.tendsto_nhds_zero]
  intro δ hδ
  by_cases ht : δ = ⊤
  · exact Eventually.of_forall fun n => by rw [ht]; exact le_top
  · have hp : 0 < δ.toReal := ENNReal.toReal_pos hδ.ne' ht
    filter_upwards [h _ hp] with n hn
    rwa [ENNReal.ofReal_toReal ht] at hn

lemma ev_le_of_tendsto {f : ℕ → ℝ≥0∞} (h : Tendsto f atTop (𝓝 0)) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, f n ≤ ENNReal.ofReal η :=
  (ENNReal.tendsto_nhds_zero.1 h) _ (by simpa using hη)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def TP (μ : Measure Ω) (Y : ℕ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {w | ε ≤ |Y n w|}) atTop (𝓝 0)

def BP (μ : Measure Ω) (Y : ℕ → Ω → ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop, μ {w | K ≤ |Y n w|} ≤ ENNReal.ofReal η

lemma TP.congr {Y Z : ℕ → Ω → ℝ} (h : TP μ Y) (he : ∀ᶠ n in atTop, ∀ w, Y n w = Z n w) :
    TP μ Z := by
  intro ε hε
  refine (h ε hε).congr' ?_
  filter_upwards [he] with n hn
  simp only [hn]

lemma TP.congr_ae {Y Z : ℕ → Ω → ℝ} (h : TP μ Y) (he : ∀ n, Y n =ᵐ[μ] Z n) : TP μ Z := by
  intro ε hε
  refine (h ε hε).congr fun n => measure_congr (Filter.eventuallyEq_set.2 ?_)
  filter_upwards [he n] with w hw
  simp only [Set.mem_setOf_eq, hw]

lemma BP.congr {Y Z : ℕ → Ω → ℝ} (h : BP μ Y) (he : ∀ᶠ n in atTop, ∀ w, Y n w = Z n w) :
    BP μ Z := by
  intro η hη
  obtain ⟨K, hK, hev⟩ := h η hη
  refine ⟨K, hK, ?_⟩
  filter_upwards [hev, he] with n h1 h2
  simpa only [h2] using h1

lemma TP.add {Y Z : ℕ → Ω → ℝ} (hY : TP μ Y) (hZ : TP μ Z) : TP μ (fun n w => Y n w + Z n w) := by
  intro ε hε
  refine tendsto_zero_of_ofReal fun η hη => ?_
  filter_upwards [ev_le_of_tendsto (hY (ε / 2) (by positivity)) (half_pos hη),
    ev_le_of_tendsto (hZ (ε / 2) (by positivity)) (half_pos hη)] with n h1 h2
  have hsub : {w | ε ≤ |Y n w + Z n w|} ⊆ {w | ε / 2 ≤ |Y n w|} ∪ {w | ε / 2 ≤ |Z n w|} := by
    intro w hw
    simp only [Set.mem_setOf_eq, Set.mem_union] at *
    by_contra hc; push Not at hc
    have := abs_add_le (Y n w) (Z n w); linarith
  calc μ {w | ε ≤ |Y n w + Z n w|} ≤ μ {w | ε / 2 ≤ |Y n w|} + μ {w | ε / 2 ≤ |Z n w|} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

lemma TP.neg {Y : ℕ → Ω → ℝ} (hY : TP μ Y) : TP μ (fun n w => -Y n w) := by
  intro ε hε; simpa only [abs_neg] using hY ε hε

lemma TP.sub {Y Z : ℕ → Ω → ℝ} (hY : TP μ Y) (hZ : TP μ Z) : TP μ (fun n w => Y n w - Z n w) := by
  simpa only [sub_eq_add_neg] using hY.add hZ.neg

lemma TP.zero : TP μ (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) := by
  intro ε hε
  simp only [abs_zero]
  have : {w : Ω | ε ≤ 0} = ∅ := by ext w; simp [not_le.2 hε]
  simp [this]

lemma TP.of_le {Y Z : ℕ → Ω → ℝ} (hY : TP μ Y) (h : ∀ᶠ n in atTop, ∀ w, |Z n w| ≤ |Y n w|) :
    TP μ Z := by
  intro ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hY ε hε)
    (Eventually.of_forall fun n => bot_le) ?_
  filter_upwards [h] with n hn
  exact measure_mono fun w hw => le_trans hw (hn w)

lemma TP.sum {ι : Type*} (s : Finset ι) {Y : ι → ℕ → Ω → ℝ} (h : ∀ i ∈ s, TP μ (Y i)) :
    TP μ (fun n w => ∑ i ∈ s, Y i n w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (TP.zero (μ := μ))
  | insert a s ha ih =>
    have h1 := h a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => h i (Finset.mem_insert_of_mem hi)
    have := h1.add h2
    refine this.congr (Eventually.of_forall fun n w => ?_)
    rw [Finset.sum_insert ha]

lemma TP.bp {Y : ℕ → Ω → ℝ} (hY : TP μ Y) : BP μ Y := fun η hη =>
  ⟨1, one_pos, ev_le_of_tendsto (hY 1 one_pos) hη⟩

lemma BP.mul_TP {Y Z : ℕ → Ω → ℝ} (hY : BP μ Y) (hZ : TP μ Z) :
    TP μ (fun n w => Y n w * Z n w) := by
  intro ε hε
  refine tendsto_zero_of_ofReal fun η hη => ?_
  obtain ⟨K, hK, hev⟩ := hY (η / 2) (half_pos hη)
  filter_upwards [hev, ev_le_of_tendsto (hZ (ε / K) (by positivity)) (half_pos hη)] with n h1 h2
  have hsub : {w | ε ≤ |Y n w * Z n w|} ⊆ {w | K ≤ |Y n w|} ∪ {w | ε / K ≤ |Z n w|} := by
    intro w hw
    simp only [Set.mem_setOf_eq, Set.mem_union] at *
    by_contra hc; push Not at hc
    rw [abs_mul] at hw
    have h3 : |Y n w| * |Z n w| ≤ K * (ε / K) :=
      mul_le_mul hc.1.le hc.2.le (abs_nonneg _) hK.le
    rw [mul_div_cancel₀ _ hK.ne'] at h3
    have h4 : |Y n w| * |Z n w| < K * (ε / K) :=
      mul_lt_mul' hc.1.le hc.2 (abs_nonneg _) hK
    rw [mul_div_cancel₀ _ hK.ne'] at h4
    linarith
  calc μ {w | ε ≤ |Y n w * Z n w|} ≤ μ {w | K ≤ |Y n w|} + μ {w | ε / K ≤ |Z n w|} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

lemma TP.mul_BP {Y Z : ℕ → Ω → ℝ} (hY : TP μ Y) (hZ : BP μ Z) :
    TP μ (fun n w => Y n w * Z n w) := by
  simpa only [mul_comm] using hZ.mul_TP hY

lemma BP.add {Y Z : ℕ → Ω → ℝ} (hY : BP μ Y) (hZ : BP μ Z) : BP μ (fun n w => Y n w + Z n w) := by
  intro η hη
  obtain ⟨K1, hK1, h1⟩ := hY (η / 2) (half_pos hη)
  obtain ⟨K2, hK2, h2⟩ := hZ (η / 2) (half_pos hη)
  refine ⟨K1 + K2, by positivity, ?_⟩
  filter_upwards [h1, h2] with n h1 h2
  have hsub : {w | K1 + K2 ≤ |Y n w + Z n w|} ⊆ {w | K1 ≤ |Y n w|} ∪ {w | K2 ≤ |Z n w|} := by
    intro w hw
    simp only [Set.mem_setOf_eq, Set.mem_union] at *
    by_contra hc; push Not at hc
    have := abs_add_le (Y n w) (Z n w); linarith
  calc μ {w | K1 + K2 ≤ |Y n w + Z n w|} ≤ μ {w | K1 ≤ |Y n w|} + μ {w | K2 ≤ |Z n w|} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

lemma BP.mul {Y Z : ℕ → Ω → ℝ} (hY : BP μ Y) (hZ : BP μ Z) : BP μ (fun n w => Y n w * Z n w) := by
  intro η hη
  obtain ⟨K1, hK1, h1⟩ := hY (η / 2) (half_pos hη)
  obtain ⟨K2, hK2, h2⟩ := hZ (η / 2) (half_pos hη)
  refine ⟨K1 * K2, by positivity, ?_⟩
  filter_upwards [h1, h2] with n h1 h2
  have hsub : {w | K1 * K2 ≤ |Y n w * Z n w|} ⊆ {w | K1 ≤ |Y n w|} ∪ {w | K2 ≤ |Z n w|} := by
    intro w hw
    simp only [Set.mem_setOf_eq, Set.mem_union] at *
    by_contra hc; push Not at hc
    rw [abs_mul] at hw
    have := mul_lt_mul' hc.1.le hc.2 (abs_nonneg _) hK1
    linarith
  calc μ {w | K1 * K2 ≤ |Y n w * Z n w|} ≤ μ {w | K1 ≤ |Y n w|} + μ {w | K2 ≤ |Z n w|} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add h1 h2
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

lemma TP.det {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) : TP μ (fun n _ => a n) := by
  intro ε hε
  have : ∀ᶠ n in atTop, |a n| < ε := by
    have h0 : Tendsto (fun n => |a n|) atTop (𝓝 0) := by simpa using ha.abs
    exact h0.eventually (Iio_mem_nhds hε)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [this] with n hn
  have : {w : Ω | ε ≤ |a n|} = ∅ := by ext w; simp [not_le.2 hn]
  simp [this]

lemma BP.det {a : ℕ → ℝ} {C : ℝ} (ha : ∀ᶠ n in atTop, |a n| ≤ C) : BP μ (fun n _ => a n) := by
  intro η hη
  refine ⟨|C| + 1, by positivity, ?_⟩
  filter_upwards [ha] with n hn
  have : {w : Ω | |C| + 1 ≤ |a n|} = ∅ := by
    ext w; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    linarith [le_abs_self C]
  simp [this]

lemma BP.single [IsFiniteMeasure μ] {Z : Ω → ℝ} (hZ : AEMeasurable Z μ) :
    BP μ (fun _ w => Z w) := by
  intro η hη
  set Z' := hZ.mk Z
  have hZ' : Measurable Z' := hZ.measurable_mk
  have hS : Tendsto (fun K : ℕ => μ {w | (K : ℝ) ≤ |Z' w|}) atTop (𝓝 0) := by
    have hanti : Antitone (fun K : ℕ => {w | (K : ℝ) ≤ |Z' w|}) := by
      intro a b hab w hw
      simp only [Set.mem_setOf_eq] at *
      exact le_trans (by exact_mod_cast hab) hw
    have h1 := tendsto_measure_iInter_atTop (μ := μ)
      (fun K => (measurableSet_le measurable_const hZ'.abs).nullMeasurableSet) hanti
      ⟨0, measure_ne_top _ _⟩
    have h2 : (⋂ K : ℕ, {w | (K : ℝ) ≤ |Z' w|}) = ∅ := by
      ext w
      simp only [Set.mem_iInter, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall,
        not_le]
      obtain ⟨K, hK⟩ := exists_nat_gt |Z' w|
      exact ⟨K, hK⟩
    rwa [h2, measure_empty] at h1
  obtain ⟨K, hK⟩ := (ev_le_of_tendsto hS hη).exists_forall_of_atTop
  refine ⟨K + 1, by positivity, Eventually.of_forall fun n => ?_⟩
  calc μ {w | (K : ℝ) + 1 ≤ |Z w|} = μ {w | (K : ℝ) + 1 ≤ |Z' w|} := by
        refine measure_congr (Filter.eventuallyEq_set.2 ?_)
        filter_upwards [hZ.ae_eq_mk] with w hw
        simp only [Set.mem_setOf_eq, hw, Z']
    _ ≤ μ {w | ((K + 1 : ℕ) : ℝ) ≤ |Z' w|} := by
        refine measure_mono fun w hw => ?_
        simp only [Set.mem_setOf_eq, Nat.cast_add, Nat.cast_one] at *; exact hw
    _ ≤ ENNReal.ofReal η := hK (K + 1) (by omega)

lemma tim_of_TP {X : ℕ → Ω → ℝ} {x : Ω → ℝ} (h : TP μ (fun n w => X n w - x w)) :
    TendstoInMeasure μ X atTop x := by
  intro ε hε
  by_cases ht : ε = ⊤
  · have : ∀ n, {w | ε ≤ edist (X n w) (x w)} = ∅ := fun n => by
      ext w; simp [ht, edist_ne_top]
    simp [this]
  · have hp : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' ht
    refine (h _ hp).congr fun n => ?_
    congr 1; ext w
    simp only [Set.mem_setOf_eq]
    rw [edist_dist, Real.dist_eq, ENNReal.le_ofReal_iff_toReal_le ht (abs_nonneg _)]

end UnstructuredDemand.P2K

open Filter MeasureTheory Topology
open scoped ENNReal

namespace UnstructuredDemand.P7

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma wp1_mono {P Q : ℕ → Ω → Prop} (hPQ : ∀ n w, P n w → Q n w)
    (hP : WithProbabilityOne μ P) : WithProbabilityOne μ Q := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hP (fun n => zero_le)
    (fun n => measure_mono fun w hw => fun h => hw (hPQ n w h))

lemma wp1_and {P Q : ℕ → Ω → Prop} (hP : WithProbabilityOne μ P) (hQ : WithProbabilityOne μ Q) :
    WithProbabilityOne μ (fun n w => P n w ∧ Q n w) := by
  have h := hP.add hQ
  rw [add_zero] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun n => zero_le)
    (fun n => ?_)
  refine (measure_mono fun w hw => ?_).trans (measure_union_le _ _)
  simp only [Set.mem_setOf_eq, not_and_or] at hw
  exact hw

lemma wp1_ae {R : Ω → Prop} (hR : ∀ᵐ w ∂μ, R w) : WithProbabilityOne μ (fun _ w => R w) := by
  have h0 : μ {w | ¬ R w} = 0 := ae_iff.1 hR
  unfold WithProbabilityOne
  simp only [h0]
  exact tendsto_const_nhds

lemma wp1_eventually {P Q : ℕ → Ω → Prop} (hPQ : ∀ᶠ n in atTop, ∀ w, P n w → Q n w)
    (hP : WithProbabilityOne μ P) : WithProbabilityOne μ Q := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hP
    (Eventually.of_forall fun n => zero_le) ?_
  filter_upwards [hPQ] with n hn
  exact measure_mono fun w hw => fun h => hw (hn w h)

lemma wp1_true : WithProbabilityOne μ (fun (_ : ℕ) (_ : Ω) => True) := by
  unfold WithProbabilityOne; simp

lemma wp1_of_tim {E : Type*} [NormedAddCommGroup E] (f : ℕ → Ω → E) (g : Ω → E)
    (h : TendstoInMeasure μ f atTop g) (ε : ℝ) (hε : 0 < ε) :
    WithProbabilityOne μ (fun n w => ‖f n w - g w‖ < ε) := by
  have := tendstoInMeasure_iff_dist.1 h (ε / 2) (by positivity)
  have h2 : ∀ n, μ {w | ¬ ‖f n w - g w‖ < ε} ≤ μ {w | ε / 2 ≤ dist (f n w) (g w)} := by
    intro n
    refine measure_mono fun w hw => ?_
    simp only [Set.mem_setOf_eq, not_lt] at hw ⊢
    rw [dist_eq_norm]; linarith
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun n => zero_le) h2

lemma tim_of_wp1 {E : Type*} [NormedAddCommGroup E] (f : ℕ → Ω → E) (g : Ω → E)
    (h : ∀ ε > 0, WithProbabilityOne μ (fun n w => ‖f n w - g w‖ < ε)) :
    TendstoInMeasure μ f atTop g := by
  rw [tendstoInMeasure_iff_dist]
  intro ε hε
  have := h ε hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun n => zero_le)
    (fun n => measure_mono fun w hw => ?_)
  simp only [Set.mem_setOf_eq, not_lt] at hw ⊢
  rwa [dist_eq_norm] at hw

lemma stochLittleO_one_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : ℕ → Ω → E) :
    StochLittleO μ X (fun _ => 1) ↔ ∀ ε > 0, WithProbabilityOne μ (fun n w => ‖X n w‖ < ε) := by
  unfold StochLittleO
  simp only [inv_one, one_smul]
  constructor
  · intro h ε hε
    simpa using wp1_of_tim X (fun _ => 0) h ε hε
  · intro h
    exact tim_of_wp1 X (fun _ => 0) (fun ε hε => by simpa using h ε hε)

lemma wp1_forall {ι : Type*} [Fintype ι] (P : ι → ℕ → Ω → Prop)
    (h : ∀ a, WithProbabilityOne μ (P a)) : WithProbabilityOne μ (fun n w => ∀ a, P a n w) := by
  have hs : Tendsto (fun n => ∑ a, μ {w | ¬ P a n w}) atTop (𝓝 (∑ _a : ι, (0 : ℝ≥0∞))) :=
    tendsto_finset_sum _ fun a _ => h a
  rw [Finset.sum_const_zero] at hs
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hs (fun n => zero_le)
    (fun n => ?_)
  have : {w | ¬ ∀ a, P a n w} = ⋃ a, {w | ¬ P a n w} := by
    ext w; simp
  rw [this]
  exact measure_iUnion_fintype_le μ _

end UnstructuredDemand.P7

open Filter Topology MeasureTheory

namespace UnstructuredDemand.P7

variable {X : Type*} [MeasurableSpace X] {d : ℕ}

noncomputable def stepv (g : Vec d) (l : Fin d) (k : ℕ) : Vec d :=
  g + ((k : ℝ) + 1)⁻¹ • (Pi.single l 1 : Vec d)

open Classical in

noncomputable def dq (N : Set (Vec d)) (f : Vec d → X → ℝ) (g : Vec d) (l : Fin d) (x : X) : ℝ :=
  limsup (fun k : ℕ => if stepv g l k ∈ N then
    ((k : ℝ) + 1) * (f (stepv g l k) x - f g x) else 0) atTop

lemma measurable_dq (N : Set (Vec d)) (f : Vec d → X → ℝ) (hf : ∀ g ∈ N, Measurable (f g))
    (g : Vec d) (hg : g ∈ N) (l : Fin d) : Measurable (dq N f g l) := by
  classical
  refine Measurable.limsup (fun k => ?_)
  split_ifs with h
  · exact measurable_const.mul ((hf _ h).sub (hf g hg))
  · exact measurable_const

lemma tendsto_stepv (g : Vec d) (l : Fin d) : Tendsto (stepv g l) atTop (𝓝 g) := by
  have h : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝 0) := by
    have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
    simpa [one_div] using this
  have := (h.smul_const (Pi.single l 1 : Vec d)).const_add g
  unfold stepv
  simpa using this

lemma dq_eq (N : Set (Vec d)) (hN : IsOpen N) (f : Vec d → X → ℝ) (g : Vec d) (hg : g ∈ N)
    (l : Fin d) (x : X) (hd : DifferentiableAt ℝ (fun g' => f g' x) g) :
    dq N f g l x = fderiv ℝ (fun g' => f g' x) g (Pi.single l 1) := by
  classical
  set v : Vec d := Pi.single l 1
  have hh : HasDerivAt (fun t : ℝ => f (g + t • v) x) (fderiv ℝ (fun g' => f g' x) g v) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => g + t • v) v 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add g
    have h2 : HasFDerivAt (fun g' => f g' x) (fderiv ℝ (fun g' => f g' x) g) (g + (0:ℝ) • v) := by
      simpa using hd.hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  have hslope := hh.tendsto_slope_zero
  have ht : Tendsto (fun k : ℕ => ((k : ℝ) + 1)⁻¹) atTop (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k => ?_⟩
    · have := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
      simpa [one_div] using this
    · simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; positivity
  have hcomp := hslope.comp ht
  have hev : ∀ᶠ k in atTop, stepv g l k ∈ N := (tendsto_stepv g l) (hN.mem_nhds hg)
  apply Tendsto.limsup_eq
  refine hcomp.congr' ?_
  filter_upwards [hev] with k hk
  rw [if_pos hk]
  simp only [Function.comp_apply, zero_smul, add_zero, zero_add, smul_eq_mul, inv_inv, stepv, v]

end UnstructuredDemand.P7

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace UnstructuredDemand.P2K

open UnstructuredDemand.P7

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

lemma TP_iff_wp1 {Y : ℕ → Ω → ℝ} :
    TP μ Y ↔ ∀ ε : ℝ, 0 < ε → WithProbabilityOne μ (fun n w => |Y n w| < ε) := by
  unfold TP WithProbabilityOne
  simp only [not_lt]

lemma wp1_le_of_wp1 {P : ℕ → Ω → Prop} (hP : WithProbabilityOne μ P) {η : ℝ} (hη : 0 < η) :
    ∀ᶠ n in atTop, μ {w | ¬ P n w} ≤ ENNReal.ofReal η := ev_le_of_tendsto hP hη

lemma rate_facts {d : ℕ} (γHat : ℕ → Ω → Vec d) (γ0 : Vec d)
    (hγ : StochLittleO μ (fun n w ↦ γHat n w - γ0) (inversePowerRate (1 / 4))) :
    (∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖γHat n w - γ0‖ < δ)) ∧
    TP μ (fun n w => Real.sqrt n * ‖γHat n w - γ0‖ ^ 2) := by
  have hw : ∀ ε : ℝ, 0 < ε → WithProbabilityOne μ (fun n w =>
      ‖(inversePowerRate (1 / 4) n)⁻¹ • (γHat n w - γ0)‖ < ε) := fun ε hε => by
    have := wp1_of_tim _ _ hγ ε hε
    simpa using this
  have hrate : ∀ n : ℕ, 0 < n → (inversePowerRate (1 / 4) n)⁻¹ = (n : ℝ) ^ ((1 : ℝ) / 4) := by
    intro n hn
    unfold inversePowerRate
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    rw [show Real.rpow (n : ℝ) (-(1 / 4)) = (n : ℝ) ^ (-((1 : ℝ) / 4)) from rfl,
      Real.rpow_neg hn'.le, inv_inv]
  have key : ∀ n : ℕ, 0 < n → ∀ w,
      ‖(inversePowerRate (1 / 4) n)⁻¹ • (γHat n w - γ0)‖ = (n : ℝ) ^ ((1 : ℝ) / 4) * ‖γHat n w - γ0‖ := by
    intro n hn w
    rw [norm_smul, hrate n hn, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  constructor
  · intro δ hδ
    refine wp1_eventually ?_ (hw δ hδ)
    filter_upwards [eventually_gt_atTop 0] with n hn w h
    rw [key n hn w] at h
    have h1 : (1 : ℝ) ≤ (n : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.one_le_rpow (by exact_mod_cast hn) (by norm_num)
    nlinarith [norm_nonneg (γHat n w - γ0)]
  · rw [TP_iff_wp1]
    intro ε hε
    refine wp1_eventually ?_ (hw (Real.sqrt ε) (Real.sqrt_pos.2 hε))
    filter_upwards [eventually_gt_atTop 0] with n hn w h
    rw [key n hn w] at h
    have hn' : (0 : ℝ) < n := by exact_mod_cast hn
    have hsq : Real.sqrt n = ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hn'.le, Real.sqrt_eq_rpow]; norm_num
    rw [abs_of_nonneg (by positivity), hsq]
    have h0 : 0 ≤ (n : ℝ) ^ ((1 : ℝ) / 4) * ‖γHat n w - γ0‖ := by positivity
    have : ((n : ℝ) ^ ((1 : ℝ) / 4) * ‖γHat n w - γ0‖) ^ 2 < ε := by
      calc _ < Real.sqrt ε ^ 2 := pow_lt_pow_left₀ h h0 (by norm_num)
        _ = ε := Real.sq_sqrt hε.le
    calc ((n : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 * ‖γHat n w - γ0‖ ^ 2
        = ((n : ℝ) ^ ((1 : ℝ) / 4) * ‖γHat n w - γ0‖) ^ 2 := by ring
      _ < ε := this

theorem ulln_hat [IsProbabilityMeasure μ] {X : Type*} [MeasurableSpace X] {d : ℕ}
    (ξ : ℕ → Ω → X) (hξ : ∀ i, Measurable (ξ i)) (hind : iIndepFun ξ μ)
    (hid : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ)
    (N : Set (Vec d)) (hN : IsOpen N) (γ0 : Vec d) (hγ0 : γ0 ∈ N)
    (Φ : Vec d → X → ℝ) (hΦ : ∀ g ∈ N, Measurable (Φ g))
    (D : Ω → ℝ) (hD : Integrable D μ)
    (hcont : ∀ i, ∀ᵐ ω ∂μ, ContinuousOn (fun g => Φ g (ξ i ω)) N)
    (hbound : ∀ᵐ ω ∂μ, ∀ g ∈ N, |Φ g (ξ 0 ω)| ≤ D ω)
    (γHat : ℕ → Ω → Vec d) (hγ : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖γHat n w - γ0‖ < δ)) :
    TP μ (fun n w => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Φ (γHat n w) (ξ i w) -
      ∫ ω, Φ γ0 (ξ 0 ω) ∂μ) := by
  rw [TP_iff_wp1]
  intro ε hε
  obtain ⟨δ, hδ, hU⟩ := local_ulln μ ξ hξ hind hid N hN γ0 hγ0 Φ hΦ D hD hcont hbound (ε / 2)
    (by positivity)
  refine wp1_mono (fun n w h => ?_) (wp1_and hU (hγ δ hδ))
  have := h.1 (γHat n w) h.2
  linarith

end UnstructuredDemand.P2K

open Filter Topology Set

namespace UnstructuredDemand.P2K

variable {d : ℕ}

lemma norm_single_le (l : Fin d) : ‖(Pi.single l 1 : Vec d)‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  by_cases h : i = l
  · subst h; simp
  · simp [Pi.single_apply, h]

lemma clm_apply_sum {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (T : Vec d →L[ℝ] F)
    (v : Vec d) : T v = ∑ l, v l • T (Pi.single l 1) := by
  conv_lhs => rw [← Finset.univ_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show (Pi.single l (v l) : Vec d) = v l • (Pi.single l 1 : Vec d) by
    rw [← Pi.single_smul]; simp]
  rw [map_smul]

lemma clm_norm_le_of_entries (T : Vec d →L[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ l, |T (Pi.single l 1)| ≤ C) : ‖T‖ ≤ d * C := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v => ?_
  rw [clm_apply_sum T v, Real.norm_eq_abs]
  calc |∑ l, v l • T (Pi.single l 1)| ≤ ∑ l, |v l • T (Pi.single l 1)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _l : Fin d, ‖v‖ * C := Finset.sum_le_sum fun l _ => by
        rw [smul_eq_mul, abs_mul]
        have : |v l| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_le_pi_norm v l
        exact mul_le_mul this (h l) (abs_nonneg _) (norm_nonneg _)
    _ = d * C * ‖v‖ := by simp; ring

theorem taylor2 (F : Vec d → ℝ) (B : Set (Vec d)) (hB : IsOpen B) (hBc : Convex ℝ B)
    (hF : ∀ g ∈ B, DifferentiableAt ℝ F g)
    (hF2 : ∀ l, ∀ g ∈ B, DifferentiableAt ℝ (fun g => fderiv ℝ F g (Pi.single l 1)) g)
    {L : ℝ} (hL : 0 ≤ L)
    (hH : ∀ g ∈ B, ∀ l m, |fderiv ℝ (fun g => fderiv ℝ F g (Pi.single l 1)) g (Pi.single m 1)| ≤ L)
    {a b : Vec d} (ha : a ∈ B) (hb : b ∈ B) :
    |F b - F a - ∑ l, (b l - a l) * fderiv ℝ F a (Pi.single l 1)| ≤ d * (d * L) * ‖b - a‖ ^ 2 := by
  have h1 : ∀ l, ∀ x ∈ B, |fderiv ℝ F x (Pi.single l 1) - fderiv ℝ F a (Pi.single l 1)| ≤
      d * L * ‖x - a‖ := by
    intro l x hx
    have := hBc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
      (f := fun g => fderiv ℝ F g (Pi.single l 1)) (fun g hg => hF2 l g hg)
      (fun g hg => clm_norm_le_of_entries _ hL fun m => hH g hg l m) ha hx
    simpa [Real.norm_eq_abs] using this
  set G : Vec d → ℝ := fun x => F x - ∑ l, x l * fderiv ℝ F a (Pi.single l 1) with hG
  have hlin : ∀ x, HasFDerivAt (fun x : Vec d => ∑ l, x l * fderiv ℝ F a (Pi.single l 1))
      (∑ l, fderiv ℝ F a (Pi.single l 1) • ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ : Fin d => ℝ) l) x := by
    intro x
    refine HasFDerivAt.fun_sum fun l _ => ?_
    have := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) l).hasFDerivAt
      (x := x)
    have h2 := this.mul_const (fderiv ℝ F a (Pi.single l 1))
    refine h2.congr_fderiv ?_
    ext v; simp [mul_comm]
  have hGd : ∀ x ∈ B, HasFDerivAt G (fderiv ℝ F x - ∑ l, fderiv ℝ F a (Pi.single l 1) •
      ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d => ℝ) l) x := fun x hx =>
    (hF x hx).hasFDerivAt.sub (hlin x)
  have hseg : segment ℝ a b ⊆ B := hBc.segment_subset ha hb
  have hbound : ∀ x ∈ segment ℝ a b, ‖fderiv ℝ G x‖ ≤ d * (d * L) * ‖b - a‖ := by
    intro x hx
    rw [(hGd x (hseg hx)).fderiv]
    have hxa : ‖x - a‖ ≤ ‖b - a‖ := by
      obtain ⟨s, t, hs, ht, hst, rfl⟩ := hx
      have : s • a + t • b - a = t • (b - a) := by
        rw [show s = 1 - t by linarith, sub_smul, one_smul, smul_sub]; abel
      rw [this, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht]
      nlinarith [norm_nonneg (b - a)]
    refine (clm_norm_le_of_entries _ (C := (d : ℝ) * L * ‖b - a‖) (by positivity)
      fun l => ?_).trans (le_of_eq (by ring))
    simp only [ContinuousLinearMap.sub_apply, ContinuousLinearMap.coe_sum', Finset.sum_apply,
      ContinuousLinearMap.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
    have e : ∑ k, fderiv ℝ F a (Pi.single k 1) * (Pi.single l (1 : ℝ) : Vec d) k =
        fderiv ℝ F a (Pi.single l 1) := by
      rw [Finset.sum_eq_single l]
      · simp
      · intro k _ hk; simp [Pi.single_apply, hk]
      · simp
    rw [e]
    calc _ ≤ d * L * ‖x - a‖ := h1 l x (hseg hx)
      _ ≤ d * L * ‖b - a‖ := by gcongr
  have hmvt := (convex_segment a b).norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ) (f := G)
    (fun x hx => (hGd x (hseg hx)).differentiableAt) hbound (left_mem_segment ℝ a b)
    (right_mem_segment ℝ a b)
  have hval : G b - G a = F b - F a - ∑ l, (b l - a l) * fderiv ℝ F a (Pi.single l 1) := by
    simp only [hG, sub_mul, Finset.sum_sub_distrib]; ring
  rw [← hval, ← Real.norm_eq_abs]
  calc ‖G b - G a‖ ≤ d * (d * L) * ‖b - a‖ * ‖b - a‖ := hmvt
    _ = d * (d * L) * ‖b - a‖ ^ 2 := by ring

end UnstructuredDemand.P2K

open Filter Topology Set

namespace UnstructuredDemand.P2K

open UnstructuredDemand.P7

variable {d q : ℕ}

lemma fderiv_comp_apply' (F : Vec d → Vec q) (g : Vec d) (hd : DifferentiableAt ℝ F g) (a : Fin q)
    (v : Vec d) : fderiv ℝ (fun g => F g a) g v = fderiv ℝ F g v a := by
  have h : HasFDerivAt (fun g => F g a)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) a).comp (fderiv ℝ F g)) g :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) a).hasFDerivAt.comp g hd.hasFDerivAt
  rw [h.fderiv]; rfl

lemma second_partial (F : Vec d → Vec q) (N : Set (Vec d)) (hN : IsOpen N)
    (hF : ContDiffOn ℝ 2 F N) (g : Vec d) (hg : g ∈ N) (a : Fin q) (l m : Fin d) :
    DifferentiableAt ℝ (fun g => fderiv ℝ (fun g => F g a) g (Pi.single l 1)) g ∧
    fderiv ℝ (fun g => fderiv ℝ (fun g => F g a) g (Pi.single l 1)) g (Pi.single m 1) =
      fderiv ℝ (fderiv ℝ F) g (Pi.single m 1) (Pi.single l 1) a := by
  have hdF : ∀ g ∈ N, DifferentiableAt ℝ F g := fun g hg =>
    (hF.contDiffAt (hN.mem_nhds hg)).differentiableAt (by norm_num)
  have hF1 : ContDiffOn ℝ 1 (fderiv ℝ F) N := hF.fderiv_of_isOpen hN (by norm_num)
  have hdd : DifferentiableAt ℝ (fderiv ℝ F) g :=
    (hF1.contDiffAt (hN.mem_nhds hg)).differentiableAt (by norm_num)
  set Λ : (Vec d →L[ℝ] Vec q) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin q => ℝ) a).comp
      (ContinuousLinearMap.apply ℝ (Vec q) (Pi.single l (1 : ℝ) : Vec d))
  have heq : (fun g => fderiv ℝ (fun g => F g a) g (Pi.single l 1)) =ᶠ[𝓝 g]
      fun g => Λ (fderiv ℝ F g) := by
    filter_upwards [hN.mem_nhds hg] with g' hg'
    rw [fderiv_comp_apply' F g' (hdF g' hg')]; rfl
  have hΛ : HasFDerivAt (fun g => Λ (fderiv ℝ F g)) (Λ.comp (fderiv ℝ (fderiv ℝ F) g)) g :=
    Λ.hasFDerivAt.comp g hdd.hasFDerivAt
  have hh := hΛ.congr_of_eventuallyEq heq
  refine ⟨hh.differentiableAt, ?_⟩
  rw [hh.fderiv]; rfl

lemma abs_second_le (F : Vec d → Vec q) (N : Set (Vec d)) (hN : IsOpen N)
    (hF : ContDiffOn ℝ 2 F N) (g : Vec d) (hg : g ∈ N) (a : Fin q) (l m : Fin d) :
    |fderiv ℝ (fun g => fderiv ℝ (fun g => F g a) g (Pi.single l 1)) g (Pi.single m 1)| ≤
      ‖fderiv ℝ (fderiv ℝ F) g‖ := by
  rw [(second_partial F N hN hF g hg a l m).2, ← Real.norm_eq_abs]
  refine (norm_le_pi_norm _ a).trans ?_
  refine ((fderiv ℝ (fderiv ℝ F) g (Pi.single m 1)).le_opNorm _).trans ?_
  refine (mul_le_of_le_one_right (norm_nonneg _) (norm_single_le l)).trans ?_
  refine ((fderiv ℝ (fderiv ℝ F) g).le_opNorm _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_single_le m)

lemma abs_first_le (F : Vec d → Vec q) (g : Vec d) (hd : DifferentiableAt ℝ F g) (a : Fin q)
    (l : Fin d) : |fderiv ℝ (fun g => F g a) g (Pi.single l 1)| ≤ ‖fderiv ℝ F g‖ := by
  rw [fderiv_comp_apply' F g hd, ← Real.norm_eq_abs]
  refine (norm_le_pi_norm _ a).trans ?_
  refine ((fderiv ℝ F g).le_opNorm _).trans ?_
  exact mul_le_of_le_one_right (norm_nonneg _) (norm_single_le l)

lemma contOn_first (F : Vec d → Vec q) (N : Set (Vec d)) (hN : IsOpen N)
    (hF : ContDiffOn ℝ 2 F N) (a : Fin q) (l : Fin d) :
    ContinuousOn (fun g => fderiv ℝ (fun g => F g a) g (Pi.single l 1)) N := by
  have hc : ContinuousOn (fderiv ℝ F) N := hF.continuousOn_fderiv_of_isOpen hN (by norm_num)
  have hdF : ∀ g ∈ N, DifferentiableAt ℝ F g := fun g hg =>
    (hF.contDiffAt (hN.mem_nhds hg)).differentiableAt (by norm_num)
  have h2 : ContinuousOn (fun g => fderiv ℝ F g (Pi.single l 1) a) N :=
    (continuous_apply a).comp_continuousOn
      ((ContinuousLinearMap.apply ℝ (Vec q) (Pi.single l (1 : ℝ) : Vec d)).continuous.comp_continuousOn hc)
  exact h2.congr fun g hg => fderiv_comp_apply' F g (hdF g hg) a _

lemma contOn_second (F : Vec d → Vec q) (N : Set (Vec d)) (hN : IsOpen N)
    (hF : ContDiffOn ℝ 2 F N) (a : Fin q) (l m : Fin d) :
    ContinuousOn (fun g => fderiv ℝ (fun g => fderiv ℝ (fun g => F g a) g (Pi.single l 1)) g
      (Pi.single m 1)) N := by
  have hF1 : ContDiffOn ℝ 1 (fderiv ℝ F) N := hF.fderiv_of_isOpen hN (by norm_num)
  have hc : ContinuousOn (fderiv ℝ (fderiv ℝ F)) N := hF1.continuousOn_fderiv_of_isOpen hN le_rfl
  have h2 : ContinuousOn (fun g => fderiv ℝ (fderiv ℝ F) g (Pi.single m 1) (Pi.single l 1) a) N :=
    (continuous_apply a).comp_continuousOn
      ((ContinuousLinearMap.apply ℝ (Vec q) (Pi.single l (1 : ℝ) : Vec d)).continuous.comp_continuousOn
        ((ContinuousLinearMap.apply ℝ (Vec d →L[ℝ] Vec q) (Pi.single m (1 : ℝ) : Vec d)).continuous.comp_continuousOn hc))
  exact h2.congr fun g hg => (second_partial F N hN hF g hg a l m).2

lemma dq_first {X : Type*} [MeasurableSpace X] (N : Set (Vec d)) (hN : IsOpen N)
    (f : Vec d → X → Vec q) (x : X) (hF : ContDiffOn ℝ 2 (fun g => f g x) N) (a : Fin q)
    (g : Vec d) (hg : g ∈ N) (l : Fin d) :
    dq N (fun g x => f g x a) g l x = fderiv ℝ (fun g => f g x a) g (Pi.single l 1) := by
  refine dq_eq N hN (fun g x => f g x a) g hg l x ?_
  have hd := (hF.contDiffAt (hN.mem_nhds hg)).differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  exact differentiableAt_pi.1 hd a

lemma dq_second {X : Type*} [MeasurableSpace X] (N : Set (Vec d)) (hN : IsOpen N)
    (f : Vec d → X → Vec q) (x : X) (hF : ContDiffOn ℝ 2 (fun g => f g x) N) (a : Fin q)
    (g : Vec d) (hg : g ∈ N) (l m : Fin d) :
    dq N (fun g' x => dq N (fun g x => f g x a) g' l x) g m x =
      fderiv ℝ (fun g => fderiv ℝ (fun g => f g x a) g (Pi.single l 1)) g (Pi.single m 1) := by
  have heq : (fun g' => dq N (fun g x => f g x a) g' l x) =ᶠ[𝓝 g]
      fun g' => fderiv ℝ (fun g => f g x a) g' (Pi.single l 1) := by
    filter_upwards [hN.mem_nhds hg] with g' hg'
    exact dq_first N hN f x hF a g' hg' l
  have hd := (second_partial (fun g => f g x) N hN hF g hg a l m).1
  rw [dq_eq N hN _ g hg m x (hd.congr_of_eventuallyEq heq), heq.fderiv_eq]

end UnstructuredDemand.P2K

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace UnstructuredDemand.P2K

open UnstructuredDemand.P7

variable {Ω X : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω} {d q : ℕ}

structure IIDFam (μ : Measure Ω) (ξ : ℕ → Ω → X) (N : Set (Vec d)) (γ0 : Vec d)
    (f : Vec d → X → Vec q) (D : ℕ → Ω → ℝ) : Prop where
  hξ : ∀ i, Measurable (ξ i)
  hind : iIndepFun ξ μ
  hid : ∀ i, IdentDistrib (ξ i) (ξ 0) μ μ
  hN : IsOpen N
  hγ0 : γ0 ∈ N
  hf : ∀ g ∈ N, Measurable (f g)
  good : ∀ i, ∀ᵐ ω ∂μ, ContDiffOn ℝ 2 (fun g => f g (ξ i ω)) N ∧ ∀ g ∈ N,
    ‖f g (ξ i ω)‖ ≤ D i ω ∧ ‖fderiv ℝ (fun g => f g (ξ i ω)) g‖ ≤ D i ω ∧
      ‖fderiv ℝ (fderiv ℝ (fun g => f g (ξ i ω))) g‖ ≤ D i ω
  hD : MemLp (D 0) 2 μ

namespace IIDFam

variable {ξ : ℕ → Ω → X} {N : Set (Vec d)} {γ0 : Vec d} {f : Vec d → X → Vec q} {D : ℕ → Ω → ℝ}

lemma goodAll (P : IIDFam μ ξ N γ0 f D) : ∀ᵐ ω ∂μ, ∀ i, ContDiffOn ℝ 2 (fun g => f g (ξ i ω)) N ∧
    ∀ g ∈ N, ‖f g (ξ i ω)‖ ≤ D i ω ∧ ‖fderiv ℝ (fun g => f g (ξ i ω)) g‖ ≤ D i ω ∧
      ‖fderiv ℝ (fderiv ℝ (fun g => f g (ξ i ω))) g‖ ≤ D i ω :=
  ae_all_iff.2 P.good

lemma hDint [IsProbabilityMeasure μ] (P : IIDFam μ ξ N γ0 f D) : Integrable (D 0) μ :=
  P.hD.integrable one_le_two

lemma meas_comp (P : IIDFam μ ξ N γ0 f D) (a : Fin q) (g : Vec d) (hg : g ∈ N) :
    Measurable (fun x => f g x a) := (measurable_pi_apply a).comp (P.hf g hg)

theorem value [IsProbabilityMeasure μ] (P : IIDFam μ ξ N γ0 f D) (a : Fin q)
    (γHat : ℕ → Ω → Vec d)
    (hγ : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖γHat n w - γ0‖ < δ)) :
    TP μ (fun n w => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (γHat n w) (ξ i w) a -
      ∫ ω, f γ0 (ξ 0 ω) a ∂μ) := by
  refine ulln_hat ξ P.hξ P.hind P.hid N P.hN γ0 P.hγ0 (fun g x => f g x a)
    (fun g hg => P.meas_comp a g hg) (D 0) P.hDint (fun i => ?_) ?_ γHat hγ
  · filter_upwards [P.good i] with ω hω
    exact (continuous_apply a).comp_continuousOn hω.1.continuousOn
  · filter_upwards [P.good 0] with ω hω g hg
    rw [← Real.norm_eq_abs]
    exact (norm_le_pi_norm _ a).trans (hω.2 g hg).1

theorem partial_dq [IsProbabilityMeasure μ] (P : IIDFam μ ξ N γ0 f D) (a : Fin q) (l : Fin d)
    (γHat : ℕ → Ω → Vec d)
    (hγ : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖γHat n w - γ0‖ < δ)) :
    TP μ (fun n w => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, dq N (fun g x => f g x a) (γHat n w) l (ξ i w) -
      ∫ ω, dq N (fun g x => f g x a) γ0 l (ξ 0 ω) ∂μ) := by
  refine ulln_hat ξ P.hξ P.hind P.hid N P.hN γ0 P.hγ0 (fun g x => dq N (fun g x => f g x a) g l x)
    (fun g hg => measurable_dq N _ (fun g' hg' => P.meas_comp a g' hg') g hg l) (D 0) P.hDint
    (fun i => ?_) ?_ γHat hγ
  · filter_upwards [P.good i] with ω hω
    exact (contOn_first (fun g => f g (ξ i ω)) N P.hN hω.1 a l).congr fun g hg =>
      dq_first N P.hN f (ξ i ω) hω.1 a g hg l
  · filter_upwards [P.good 0] with ω hω g hg
    rw [dq_first N P.hN f (ξ 0 ω) hω.1 a g hg l]
    have hd := (hω.1.contDiffAt (P.hN.mem_nhds hg)).differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
    exact (abs_first_le (fun g => f g (ξ 0 ω)) g hd a l).trans (hω.2 g hg).2.1

theorem prod_value [IsProbabilityMeasure μ] {q' : ℕ} {f' : Vec d → X → Vec q'} {D' : ℕ → Ω → ℝ}
    (P : IIDFam μ ξ N γ0 f D) (P' : IIDFam μ ξ N γ0 f' D') (a : Fin q) (b : Fin q')
    (γHat : ℕ → Ω → Vec d)
    (hγ : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖γHat n w - γ0‖ < δ)) :
    TP μ (fun n w => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (γHat n w) (ξ i w) a * f' (γHat n w) (ξ i w) b -
      ∫ ω, f γ0 (ξ 0 ω) a * f' γ0 (ξ 0 ω) b ∂μ) := by
  refine ulln_hat ξ P.hξ P.hind P.hid N P.hN γ0 P.hγ0 (fun g x => f g x a * f' g x b)
    (fun g hg => (P.meas_comp a g hg).mul (P'.meas_comp b g hg)) (fun ω => D 0 ω * D' 0 ω)
    (P.hD.integrable_mul P'.hD) (fun i => ?_) ?_ γHat hγ
  · filter_upwards [P.good i, P'.good i] with ω hω hω'
    exact ((continuous_apply a).comp_continuousOn hω.1.continuousOn).mul
      ((continuous_apply b).comp_continuousOn hω'.1.continuousOn)
  · filter_upwards [P.good 0, P'.good 0] with ω hω hω' g hg
    rw [abs_mul]
    have h1 : |f g (ξ 0 ω) a| ≤ D 0 ω := by
      rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ a).trans (hω.2 g hg).1
    have h2 : |f' g (ξ 0 ω) b| ≤ D' 0 ω := by
      rw [← Real.norm_eq_abs]; exact (norm_le_pi_norm _ b).trans (hω'.2 g hg).1
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

theorem tight [IsProbabilityMeasure μ] (P : IIDFam μ ξ N γ0 f D) (a : Fin q)
    (h0 : ∫ ω, f γ0 (ξ 0 ω) a ∂μ = 0) :
    BP μ (fun n w => Real.sqrt n * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f γ0 (ξ i w) a)) := by
  set Y : ℕ → Ω → ℝ := fun i w => f γ0 (ξ i w) a with hYdef
  have hm : Measurable (fun x => f γ0 x a) := P.meas_comp a γ0 P.hγ0
  have hY0 : MemLp (Y 0) 2 μ := by
    refine P.hD.of_le (hm.comp (P.hξ 0)).aestronglyMeasurable ?_
    filter_upwards [P.good 0] with ω hω
    have h1 := (hω.2 γ0 P.hγ0).1
    calc ‖Y 0 ω‖ ≤ ‖f γ0 (ξ 0 ω)‖ := norm_le_pi_norm _ a
      _ ≤ D 0 ω := h1
      _ ≤ ‖D 0 ω‖ := le_abs_self _
  have hY2 : ∀ i, MemLp (Y i) 2 μ := fun i => ((P.hid i).comp hm).memLp_iff.2 hY0
  have hYm : ∀ i, ∫ w, Y i w ∂μ = 0 := fun i => by
    rw [← h0]; exact ((P.hid i).comp hm).integral_eq
  have hindY : ∀ i k, i ≠ k → IndepFun (Y i) (Y k) μ := fun i k hik =>
    (P.hind.comp (fun _ x => f γ0 x a) (fun _ => hm)).indepFun hik
  set v : ℝ := Var[Y 0; μ] with hv
  set S : ℕ → Ω → ℝ := fun n w => ∑ i ∈ Finset.range n, Y i w with hS
  have hS2 : ∀ n, MemLp (S n) 2 μ := fun n => by
    have := memLp_finsetSum' (Finset.range n) (fun i _ => hY2 i)
    convert this using 1
    ext w; simp [hS]
  have hSmean : ∀ n, ∫ w, S n w ∂μ = 0 := fun n => by
    simp only [hS]
    rw [integral_finsetSum _ (fun i _ => (hY2 i).integrable one_le_two)]
    simp [hYm]
  have hSvar : ∀ n, Var[S n; μ] = n * v := fun n => by
    have h1 : Var[∑ i ∈ Finset.range n, Y i; μ] = ∑ i ∈ Finset.range n, Var[Y i; μ] :=
      IndepFun.variance_sum (fun i _ => hY2 i) (fun i _ k _ hik => hindY i k hik)
    have h2 : S n = ∑ i ∈ Finset.range n, Y i := by ext w; simp [hS]
    rw [h2, h1]
    have h3 : ∀ i ∈ Finset.range n, Var[Y i; μ] = v := fun i _ =>
      ((P.hid i).comp hm).variance_eq
    rw [Finset.sum_congr rfl h3]
    simp
  have hv0 : 0 ≤ v := variance_nonneg _ _
  intro η hη
  refine ⟨Real.sqrt (v / η) + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  set K := Real.sqrt (v / η) + 1
  have hK : 0 < K := by positivity
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hsq : 0 < Real.sqrt n := Real.sqrt_pos.2 hn'
  have hcheb := meas_ge_le_variance_div_sq (hS2 n) (c := K * Real.sqrt n) (by positivity)
  rw [hSvar n, hSmean n] at hcheb
  have hval : (n : ℝ) * v / (K * Real.sqrt n) ^ 2 = v / K ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hn'.le]; field_simp
  rw [hval] at hcheb
  refine le_trans (measure_mono fun w hw => ?_) (hcheb.trans (ENNReal.ofReal_le_ofReal ?_))
  · simp only [Set.mem_setOf_eq] at hw ⊢
    rw [sub_zero]
    have he : Real.sqrt n * ((n : ℝ)⁻¹ * S n w) = S n w / Real.sqrt n := by
      rw [eq_div_iff hsq.ne']
      calc Real.sqrt n * ((n : ℝ)⁻¹ * S n w) * Real.sqrt n
          = (Real.sqrt n * Real.sqrt n) * (n : ℝ)⁻¹ * S n w := by ring
        _ = S n w := by rw [Real.mul_self_sqrt hn'.le, mul_inv_cancel₀ hn'.ne', one_mul]
    have hw' : K ≤ |Real.sqrt n * ((n : ℝ)⁻¹ * S n w)| := hw
    rw [he, abs_div, abs_of_pos hsq, le_div_iff₀ hsq] at hw'
    exact hw'
  · rw [div_le_iff₀ (by positivity)]
    have h1 : v / η ≤ K ^ 2 := by
      have := Real.sq_sqrt (show 0 ≤ v / η by positivity)
      nlinarith [Real.sqrt_nonneg (v / η)]
    rw [div_le_iff₀ hη] at h1
    linarith

end IIDFam

end UnstructuredDemand.P2K

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace UnstructuredDemand.P2K

open UnstructuredDemand.P7

lemma exists_pos_le_finite {ι : Type*} [Fintype ι] (δ : ι → ℝ) (hδ : ∀ i, 0 < δ i) :
    ∃ δ0 > 0, ∀ i, δ0 ≤ δ i := by
  classical
  by_cases h : (Finset.univ : Finset ι).Nonempty
  · refine ⟨Finset.univ.inf' h δ, (Finset.lt_inf'_iff h).2 fun i _ => hδ i, fun i =>
      Finset.inf'_le _ (Finset.mem_univ i)⟩
  · refine ⟨1, one_pos, fun i => absurd ⟨i, Finset.mem_univ i⟩ h⟩

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

lemma TP.of_le_wp1 {Y Z : ℕ → Ω → ℝ} (hY : TP μ Y) {C : ℝ} (hC : 0 ≤ C)
    (h : WithProbabilityOne μ (fun n w => |Z n w| ≤ C * |Y n w|)) : TP μ Z := by
  rw [TP_iff_wp1] at hY ⊢
  intro ε hε
  refine wp1_mono (fun n w hw => ?_) (wp1_and h (hY (ε / (C + 1)) (by positivity)))
  have h2 : C * |Y n w| ≤ C * (ε / (C + 1)) := mul_le_mul_of_nonneg_left hw.2.le hC
  have h3 : C * (ε / (C + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
  linarith [hw.1]

variable {X : Type*} [MeasurableSpace X] {d q : ℕ}

lemma mean_hasFDerivAt (n : ℕ) (φ : ℕ → Vec d → ℝ) (g : Vec d)
    (hd : ∀ i, DifferentiableAt ℝ (φ i) g) :
    HasFDerivAt (fun g => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, φ i g)
      ((n : ℝ)⁻¹ • ∑ i ∈ Finset.range n, fderiv ℝ (φ i) g) g := by
  have h := HasFDerivAt.fun_sum (u := Finset.range n) (A := φ) (x := g)
    (fun i _ => (hd i).hasFDerivAt)
  exact h.const_mul _

lemma mean_fderiv_apply (n : ℕ) (φ : ℕ → Vec d → ℝ) (g : Vec d)
    (hd : ∀ i, DifferentiableAt ℝ (φ i) g) (v : Vec d) :
    fderiv ℝ (fun g => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, φ i g) g v =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, fderiv ℝ (φ i) g v := by
  rw [(mean_hasFDerivAt n φ g hd).fderiv]
  simp [ContinuousLinearMap.sum_apply]

namespace IIDFam

variable {ξ : ℕ → Ω → X} {N : Set (Vec d)} {γ0 : Vec d} {f : Vec d → X → Vec q} {D : ℕ → Ω → ℝ}

theorem taylor [IsProbabilityMeasure μ] (P : IIDFam μ ξ N γ0 f D) (a : Fin q)
    (γHat : ℕ → Ω → Vec d)
    (hγ : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖γHat n w - γ0‖ < δ))
    (hγ2 : TP μ (fun n w => Real.sqrt n * ‖γHat n w - γ0‖ ^ 2)) :
    TP μ (fun n w => Real.sqrt n *
      ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (γHat n w) (ξ i w) a -
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f γ0 (ξ i w) a -
        ∑ l, (γHat n w - γ0) l * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          fderiv ℝ (fun g => f g (ξ i w) a) (γHat n w) (Pi.single l 1)))) := by
  set Φ : Fin d × Fin d → Vec d → X → ℝ := fun p g x =>
    dq N (fun g' x => dq N (fun g x => f g x a) g' p.1 x) g p.2 x with hΦ
  have hΦm : ∀ p, ∀ g ∈ N, Measurable (Φ p g) := fun p g hg =>
    measurable_dq N _ (fun g' hg' => measurable_dq N _ (fun g'' hg'' => P.meas_comp a g'' hg'') g' hg'
      p.1) g hg p.2
  have hU : ∀ p, ∃ δ > 0, WithProbabilityOne μ (fun n w => ∀ g, ‖g - γ0‖ < δ →
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Φ p g (ξ i w) - ∫ ω, Φ p γ0 (ξ 0 ω) ∂μ| ≤ 1) := by
    intro p
    refine local_ulln μ ξ P.hξ P.hind P.hid N P.hN γ0 P.hγ0 (Φ p) (hΦm p) (D 0) P.hDint
      (fun i => ?_) ?_ 1 one_pos
    · filter_upwards [P.good i] with ω hω
      exact (contOn_second (fun g => f g (ξ i ω)) N P.hN hω.1 a p.1 p.2).congr fun g hg =>
        dq_second N P.hN f (ξ i ω) hω.1 a g hg p.1 p.2
    · filter_upwards [P.good 0] with ω hω g hg
      rw [hΦ]; simp only
      rw [dq_second N P.hN f (ξ 0 ω) hω.1 a g hg p.1 p.2]
      exact (abs_second_le (fun g => f g (ξ 0 ω)) N P.hN hω.1 g hg a p.1 p.2).trans (hω.2 g hg).2.2
  choose δf hδf hUf using hU
  obtain ⟨r, hr, hrN⟩ := Metric.isOpen_iff.1 P.hN γ0 P.hγ0
  obtain ⟨δ1, hδ1, hδ1le⟩ := exists_pos_le_finite δf hδf
  set δ := min δ1 r
  have hδ : 0 < δ := lt_min hδ1 hr
  set L : ℝ := ∑ p : Fin d × Fin d, (|∫ ω, Φ p γ0 (ξ 0 ω) ∂μ| + 1)
  have hL : 0 ≤ L := Finset.sum_nonneg fun p _ => by positivity
  have hLp : ∀ p, |∫ ω, Φ p γ0 (ξ 0 ω) ∂μ| + 1 ≤ L := fun p =>
    Finset.single_le_sum (f := fun p : Fin d × Fin d => |∫ ω, Φ p γ0 (ξ 0 ω) ∂μ| + 1)
      (fun p _ => by positivity) (Finset.mem_univ p)
  refine hγ2.of_le_wp1 (C := d * (d * L)) (by positivity) ?_
  have hev := wp1_and (wp1_and (wp1_forall _ hUf) (hγ δ hδ)) (wp1_ae P.goodAll)
  refine wp1_mono (fun n w hw => ?_) hev
  obtain ⟨⟨hH, hγn⟩, hg⟩ := hw
  set B := Metric.ball γ0 δ
  have hBN : B ⊆ N := fun g hg => hrN (Metric.ball_subset_ball (min_le_right _ _) hg)
  have hdiff : ∀ i, ∀ g ∈ B, DifferentiableAt ℝ (fun g => f g (ξ i w) a) g := fun i g hgB =>
    differentiableAt_pi.1 (((hg i).1.contDiffAt (P.hN.mem_nhds (hBN hgB))).differentiableAt
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)) a
  set F : Vec d → ℝ := fun g => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f g (ξ i w) a with hFdef
  have hFd : ∀ g ∈ B, DifferentiableAt ℝ F g := fun g hgB =>
    (mean_hasFDerivAt n (fun i g => f g (ξ i w) a) g fun i => hdiff i g hgB).differentiableAt
  have hFl : ∀ l, ∀ g ∈ B, (fun g => fderiv ℝ F g (Pi.single l 1)) =ᶠ[𝓝 g]
      fun g => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        fderiv ℝ (fun g => f g (ξ i w) a) g (Pi.single l 1) := by
    intro l g hgB
    filter_upwards [Metric.isOpen_ball.mem_nhds hgB] with g' hg'
    exact mean_fderiv_apply n (fun i g => f g (ξ i w) a) g' (fun i => hdiff i g' hg') _
  have hd2 : ∀ i l, ∀ g ∈ B, DifferentiableAt ℝ
      (fun g => fderiv ℝ (fun g => f g (ξ i w) a) g (Pi.single l 1)) g := fun i l g hgB =>
    (second_partial (fun g => f g (ξ i w)) N P.hN (hg i).1 g (hBN hgB) a l l).1
  have hF2 : ∀ l, ∀ g ∈ B, DifferentiableAt ℝ (fun g => fderiv ℝ F g (Pi.single l 1)) g :=
    fun l g hgB => ((mean_hasFDerivAt n _ g fun i => hd2 i l g hgB).differentiableAt).congr_of_eventuallyEq
      (hFl l g hgB)
  have hHB : ∀ g ∈ B, ∀ l m,
      |fderiv ℝ (fun g => fderiv ℝ F g (Pi.single l 1)) g (Pi.single m 1)| ≤ L := by
    intro g hgB l m
    rw [(hFl l g hgB).fderiv_eq, mean_fderiv_apply n _ g (fun i => hd2 i l g hgB)]
    have hgδ : ‖g - γ0‖ < δf (l, m) := by
      have : dist g γ0 < δ := hgB
      rw [dist_eq_norm] at this
      exact lt_of_lt_of_le this ((min_le_left _ _).trans (hδ1le (l, m)))
    have h1 := hH (l, m) g hgδ
    have e : ∀ i, Φ (l, m) g (ξ i w) =
        fderiv ℝ (fun g => fderiv ℝ (fun g => f g (ξ i w) a) g (Pi.single l 1)) g (Pi.single m 1) :=
      fun i => dq_second N P.hN f (ξ i w) (hg i).1 a g (hBN hgB) l m
    simp only [e] at h1
    have := abs_sub_abs_le_abs_sub ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      fderiv ℝ (fun g => fderiv ℝ (fun g => f g (ξ i w) a) g (Pi.single l 1)) g (Pi.single m 1))
      (∫ ω, Φ (l, m) γ0 (ξ 0 ω) ∂μ)
    linarith [hLp (l, m)]
  have hγB : γHat n w ∈ B := by
    show dist (γHat n w) γ0 < δ; rw [dist_eq_norm]; exact hγn
  have hT := taylor2 F B Metric.isOpen_ball (convex_ball γ0 δ) hFd hF2 hL hHB hγB
    (Metric.mem_ball_self hδ)
  have hFl' : ∀ l, fderiv ℝ F (γHat n w) (Pi.single l 1) = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      fderiv ℝ (fun g => f g (ξ i w) a) (γHat n w) (Pi.single l 1) := fun l =>
    (hFl l _ hγB).eq_of_nhds
  simp only [hFl'] at hT
  have hnorm : ‖γ0 - γHat n w‖ = ‖γHat n w - γ0‖ := norm_sub_rev _ _
  rw [hnorm] at hT
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (show 0 ≤ Real.sqrt n * ‖γHat n w - γ0‖ ^ 2 by positivity)]
  have hrw : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (γHat n w) (ξ i w) a -
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f γ0 (ξ i w) a -
        ∑ l, (γHat n w - γ0) l * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          fderiv ℝ (fun g => f g (ξ i w) a) (γHat n w) (Pi.single l 1))| =
      |F γ0 - F (γHat n w) - ∑ l, (γ0 l - γHat n w l) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          fderiv ℝ (fun g => f g (ξ i w) a) (γHat n w) (Pi.single l 1))| := by
    rw [← abs_neg]; congr 1
    simp only [hFdef, Pi.sub_apply, neg_sub, sub_mul, Finset.sum_sub_distrib]; ring
  rw [hrw]
  calc Real.sqrt n * |F γ0 - F (γHat n w) - _| ≤ Real.sqrt n * (d * (d * L) * ‖γHat n w - γ0‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hT (Real.sqrt_nonneg _)
    _ = d * (d * L) * (Real.sqrt n * ‖γHat n w - γ0‖ ^ 2) := by ring

end IIDFam

end UnstructuredDemand.P2K

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal Uniformity

namespace UnstructuredDemand.P2K

open UnstructuredDemand.P7

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

theorem cmt {Z Z' : Type*} [PseudoMetricSpace Z] [PseudoMetricSpace Z'] (Ψ : Z → Z')
    (Yn : ℕ → Ω → Z) (Y : Ω → Z)
    (hY : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => dist (Yn n w) (Y w) < δ))
    (hK : ∀ η : ℝ, 0 < η → ∃ K : Set Z, IsCompact K ∧ (∀ z ∈ K, ContinuousAt Ψ z) ∧
      μ {w | Y w ∉ K} ≤ ENNReal.ofReal η) :
    ∀ ε : ℝ, 0 < ε → WithProbabilityOne μ (fun n w => dist (Ψ (Yn n w)) (Ψ (Y w)) < ε) := by
  intro ε hε
  refine tendsto_zero_of_ofReal fun η hη => ?_
  obtain ⟨K, hKc, hKcont, hKm⟩ := hK (η / 2) (half_pos hη)
  have hU := hKc.uniformContinuousAt_of_continuousAt Ψ hKcont
    (Metric.dist_mem_uniformity hε)
  obtain ⟨δ, hδ, hδU⟩ := Metric.mem_uniformity_dist.1 hU
  filter_upwards [ev_le_of_tendsto (hY δ hδ) (half_pos hη)] with n hn
  have hsub : {w | ¬ dist (Ψ (Yn n w)) (Ψ (Y w)) < ε} ⊆
      {w | Y w ∉ K} ∪ {w | ¬ dist (Yn n w) (Y w) < δ} := by
    intro w hw
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc hw
    have h1 : dist (Y w) (Yn n w) < δ := by rw [dist_comm]; exact hc.2
    have := hδU h1 hc.1
    simp only [Set.mem_setOf_eq] at this
    rw [dist_comm] at this
    exact hw this
  calc μ {w | ¬ dist (Ψ (Yn n w)) (Ψ (Y w)) < ε}
      ≤ μ {w | Y w ∉ K} + μ {w | ¬ dist (Yn n w) (Y w) < δ} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hKm hn
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

end UnstructuredDemand.P2K

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace UnstructuredDemand.P2K

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

lemma memLp_abs_of_rpow' {μ : Measure Ω} (D : Ω → ℝ) {p : ℝ} (hp : 0 < p)
    (h : Integrable (fun w => Real.rpow |D w| p) μ) :
    MemLp (fun w => |D w|) (ENNReal.ofReal p) μ := by
  have hm : AEStronglyMeasurable (fun w => |D w|) μ := by
    have h1 := h.aestronglyMeasurable
    have hc : Continuous (fun t : ℝ => Real.rpow t p⁻¹) := by
      exact Real.continuous_rpow_const (inv_nonneg.2 hp.le)
    have := hc.comp_aestronglyMeasurable h1
    refine this.congr (Eventually.of_forall fun w => ?_)
    simp only [Function.comp_apply]
    exact Real.rpow_rpow_inv (abs_nonneg _) hp.ne'
  rw [← integrable_norm_rpow_iff hm (by simpa using hp) ENNReal.ofReal_ne_top]
  refine h.congr (Eventually.of_forall fun w => ?_)
  simp [ENNReal.toReal_ofReal hp.le, abs_abs]

end UnstructuredDemand.P2K

open Matrix

namespace UnstructuredDemand.P2

variable {m k : ℕ}

lemma dot_mulVec_symm (A : Mat m m) (hA : A.transpose = A) (x y : Vec m) :
    dotProduct x (A.mulVec y) = dotProduct y (A.mulVec x) := by
  rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hA, dotProduct_comm]

lemma dot_mulVec_transpose (B : Mat m k) (x : Vec m) (y : Vec k) :
    dotProduct x (B.mulVec y) = dotProduct (B.transpose.mulVec x) y := by
  rw [Matrix.dotProduct_mulVec, Matrix.mulVec_transpose]

lemma quad_sub (A : Mat m m) (hA : A.transpose = A) (x y : Vec m) :
    quadForm A (x - y) = quadForm A x - 2 * dotProduct x (A.mulVec y) + quadForm A y := by
  unfold quadForm
  rw [Matrix.mulVec_sub, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    dot_mulVec_symm A hA y x]
  ring

lemma inv_symm (A : Mat m m) (hA : A.transpose = A) : (A⁻¹).transpose = A⁻¹ := by
  rw [Matrix.transpose_nonsing_inv, hA]

lemma quad_inv (A : Mat m m) (hA : A.transpose = A) (hu : IsUnit A.det) (z : Vec m) :
    quadForm A (A⁻¹.mulVec z) = quadForm A⁻¹ z := by
  unfold quadForm
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec, dotProduct_comm]

lemma dot_inv (A : Mat m m) (hu : IsUnit A.det) (x z : Vec m) :
    dotProduct x (A.mulVec (A⁻¹.mulVec z)) = dotProduct x z := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]

theorem min_variance_alg {dz dm dγ τ : ℕ} (V : Mat dz dz) (G : Mat dz dγ) (K : Vec dz)
    (gk : Vec dγ) (M : Fin τ → Mat dm dγ) (W : Fin τ → Mat dm dm)
    (hVs : V.transpose = V) (hVu : IsUnit V.det) (hVp : ∀ x, 0 ≤ quadForm V x)
    (hWs : ∀ t, (W t).transpose = W t) (hWu : ∀ t, IsUnit (W t).det)
    (hWp : ∀ t x, 0 ≤ quadForm (W t) x)
    (hHu : IsUnit (G.transpose * V⁻¹ * G + ∑ t, (M t).transpose * (W t)⁻¹ * M t).det)
    (c : Vec dz) (d : Fin τ → Vec dm)
    (hcd : gk - G.transpose.mulVec c - ∑ t, (M t).transpose.mulVec (d t) = 0) :
    quadForm (G.transpose * V⁻¹ * G + ∑ t, (M t).transpose * (W t)⁻¹ * M t)⁻¹
        (gk - (G.transpose * V⁻¹).mulVec K) - quadForm V⁻¹ K ≤
      quadForm V c - 2 * dotProduct c K + ∑ t, quadForm (W t) (d t) := by
  set H := G.transpose * V⁻¹ * G + ∑ t, (M t).transpose * (W t)⁻¹ * M t with hH
  set h := gk - (G.transpose * V⁻¹).mulVec K with hh
  set lv := H⁻¹.mulVec h with hl
  have hHl : H.mulVec lv = h := by
    rw [hl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hHu, Matrix.one_mulVec]
  set ct := c - V⁻¹.mulVec K with hct
  have h1 := hVp (ct - V⁻¹.mulVec (G.mulVec lv))
  have h2 := fun t => hWp t (d t - (W t)⁻¹.mulVec ((M t).mulVec lv))
  rw [quad_sub V hVs, quad_inv V hVs hVu, dot_inv V hVu] at h1
  have h2' : ∀ t, 0 ≤ quadForm (W t) (d t) - 2 * dotProduct (d t) ((M t).mulVec lv) +
      quadForm (W t)⁻¹ ((M t).mulVec lv) := fun t => by
    have := h2 t
    rwa [quad_sub (W t) (hWs t), quad_inv (W t) (hWs t) (hWu t), dot_inv (W t) (hWu t)] at this
  have hsum := Finset.sum_nonneg fun t (_ : t ∈ Finset.univ) => h2' t
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib] at hsum
  have hcon : G.transpose.mulVec ct + ∑ t, (M t).transpose.mulVec (d t) = h := by
    rw [sub_eq_zero] at hcd
    rw [hct, hh, Matrix.mulVec_sub, ← Matrix.mulVec_mulVec, ← hcd]; abel
  have hquadH : quadForm V⁻¹ (G.mulVec lv) + ∑ t, quadForm (W t)⁻¹ ((M t).mulVec lv) =
      dotProduct lv (H.mulVec lv) := by
    rw [hH, Matrix.add_mulVec, dotProduct_add, Matrix.sum_mulVec, dotProduct_sum]
    unfold quadForm
    congr 1
    · rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dot_mulVec_transpose G.transpose lv, Matrix.transpose_transpose]
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        dot_mulVec_transpose (M t).transpose lv, Matrix.transpose_transpose]
  have hlin : dotProduct ct (G.mulVec lv) + ∑ t, dotProduct (d t) ((M t).mulVec lv) =
      dotProduct h lv := by
    rw [← hcon, add_dotProduct, sum_dotProduct]
    congr 1
    · rw [dot_mulVec_transpose]
    · exact Finset.sum_congr rfl fun t _ => by rw [dot_mulVec_transpose]
  have hct' : quadForm V ct = quadForm V c - 2 * dotProduct c K + quadForm V⁻¹ K := by
    rw [hct, quad_sub V hVs, quad_inv V hVs hVu, dot_inv V hVu]
  have hfinal : quadForm H⁻¹ h = dotProduct h lv := rfl
  have hlh : dotProduct lv (H.mulVec lv) = dotProduct h lv := by
    rw [hHl, dotProduct_comm]
  have hs2 : ∑ t, 2 * dotProduct (d t) ((M t).mulVec lv) =
      2 * ∑ t, dotProduct (d t) ((M t).mulVec lv) := by rw [Finset.mul_sum]
  rw [hfinal]
  rw [hs2] at hsum
  linarith [hquadH, hlin, hct', hlh]

end UnstructuredDemand.P2

open MeasureTheory Filter

namespace UnstructuredDemand.P2

lemma ae_eq_of_setIntegral_eq_meas {Ω : Type*} {m : MeasurableSpace Ω} [mΩ : MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (hm : m ≤ mΩ) (f g : Ω → ℝ)
    (hf : Measurable[m] f) (hg : Measurable[m] g)
    (h : ∀ A, MeasurableSet[m] A → ∫ w in A, f w ∂μ = ∫ w in A, g w ∂μ) : f =ᵐ[μ] g := by
  have key : ∀ M : ℕ, (f ⁻¹' Set.Icc (-(M : ℝ)) M ∩ g ⁻¹' Set.Icc (-(M : ℝ)) M).indicator f =ᵐ[μ]
      (f ⁻¹' Set.Icc (-(M : ℝ)) M ∩ g ⁻¹' Set.Icc (-(M : ℝ)) M).indicator g := by
    intro M
    set B := f ⁻¹' Set.Icc (-(M : ℝ)) M ∩ g ⁻¹' Set.Icc (-(M : ℝ)) M with hB
    have hBm : MeasurableSet[m] B := MeasurableSet.inter (hf measurableSet_Icc) (hg measurableSet_Icc)
    have hfi : Measurable[m] (B.indicator f) := hf.indicator hBm
    have hgi : Measurable[m] (B.indicator g) := hg.indicator hBm
    have hfb : ∀ w, ‖B.indicator f w‖ ≤ M := fun w => by
      by_cases hw : w ∈ B
      · rw [Set.indicator_of_mem hw, Real.norm_eq_abs]; exact abs_le.2 hw.1
      · rw [Set.indicator_of_notMem hw, norm_zero]; positivity
    have hgb : ∀ w, ‖B.indicator g w‖ ≤ M := fun w => by
      by_cases hw : w ∈ B
      · rw [Set.indicator_of_mem hw, Real.norm_eq_abs]; exact abs_le.2 hw.2
      · rw [Set.indicator_of_notMem hw, norm_zero]; positivity
    have hfI : Integrable (B.indicator f) μ :=
      Integrable.of_bound (hfi.mono hm le_rfl).aestronglyMeasurable M (Eventually.of_forall hfb)
    have hgI : Integrable (B.indicator g) μ :=
      Integrable.of_bound (hgi.mono hm le_rfl).aestronglyMeasurable M (Eventually.of_forall hgb)
    refine ae_eq_of_forall_setIntegral_eq_of_sigmaFinite' hm (fun s _ _ => hfI.integrableOn)
      (fun s _ _ => hgI.integrableOn) (fun s hs _ => ?_) hfi.aestronglyMeasurable
      hgi.aestronglyMeasurable
    rw [setIntegral_indicator (hm _ hBm), setIntegral_indicator (hm _ hBm)]
    exact h _ (hs.inter hBm)
  filter_upwards [ae_all_iff.2 key] with w hw
  obtain ⟨M, hM⟩ := exists_nat_ge (max |f w| |g w|)
  have hmem : w ∈ f ⁻¹' Set.Icc (-(M : ℝ)) M ∩ g ⁻¹' Set.Icc (-(M : ℝ)) M :=
    ⟨abs_le.1 ((le_max_left _ _).trans hM), abs_le.1 ((le_max_right _ _).trans hM)⟩
  have := hw M
  rwa [Set.indicator_of_mem hmem, Set.indicator_of_mem hmem] at this

lemma quadForm_smul_vec {k : ℕ} (A : Mat k k) (c : ℝ) (x : Vec k) :
    quadForm A (c • x) = c ^ 2 * quadForm A x := by
  unfold quadForm
  rw [Matrix.mulVec_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul]; ring

lemma quadForm_smul_mat {k : ℕ} (A : Mat k k) (c : ℝ) (x : Vec k) :
    quadForm (c • A) x = c * quadForm A x := by
  unfold quadForm
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]

lemma quad_pos_of_minEigenvalue {k : ℕ} (A : Mat k k) (ε : ℝ) (hε : 0 < ε)
    (h : ε ≤ minEigenvalue A) (x : Vec k) (hx : x ≠ 0) : 0 < quadForm A x := by
  have hbdd : BddBelow {r : ℝ | ∃ x : Vec k, ‖x‖ = 1 ∧ r = quadForm A x} := by
    by_contra hb
    have := Real.sInf_of_not_bddBelow hb
    unfold minEigenvalue at h
    rw [this] at h; linarith
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hmem : quadForm A (‖x‖⁻¹ • x) ∈ {r : ℝ | ∃ x : Vec k, ‖x‖ = 1 ∧ r = quadForm A x} :=
    ⟨‖x‖⁻¹ • x, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne'], rfl⟩
  have h1 := csInf_le hbdd hmem
  unfold minEigenvalue at h
  rw [quadForm_smul_vec] at h1
  have h2 : 0 < (‖x‖⁻¹) ^ 2 * quadForm A x := lt_of_lt_of_le hε (h.trans h1)
  have h3 : 0 < (‖x‖⁻¹) ^ 2 := by positivity
  exact pos_of_mul_pos_right h2 h3.le

lemma quad_nonneg_of_pos {k : ℕ} (A : Mat k k) (hpos : ∀ x : Vec k, x ≠ 0 → 0 < quadForm A x)
    (x : Vec k) : 0 ≤ quadForm A x := by
  by_cases hx : x = 0
  · simp [hx, quadForm]
  · exact (hpos x hx).le

lemma isUnit_of_quad_pos {k : ℕ} (A : Mat k k) (hpos : ∀ x : Vec k, x ≠ 0 → 0 < quadForm A x) :
    IsUnit A.det := by
  rw [← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  by_contra hne
  have hz : x - y ≠ 0 := sub_ne_zero.2 hne
  have := hpos _ hz
  unfold quadForm at this
  rw [Matrix.mulVec_sub, hxy, sub_self, dotProduct_zero] at this
  exact lt_irrefl _ this

end UnstructuredDemand.P2

namespace UnstructuredDemand.P2

variable {Ω : Type*} [MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}

lemma conditioning_le (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    (hA1 : Case1Assumption1 E μ) : E.conditioning ≤ ‹MeasurableSpace Ω› := by
  obtain ⟨-, -, -, -, -, -, -, hmkt, -, ⟨dχ, χ, hχ, hcond⟩, -⟩ := hA1
  rw [hcond]
  exact iSup_le fun t => (hχ.comp (hmkt.1 t)).comap_le

lemma microCov_symm (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA1 : Case1Assumption1 E μ) :
    ∀ᵐ w ∂μ, ∀ t, (E.microCov t w).transpose = E.microCov t w := by
  have hm := conditioning_le E μ hA1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hSm, -, -, -, hcov, -⟩ := hA1
  have h : ∀ t j k, (fun w => E.microCov t w j k) =ᵐ[μ] (fun w => E.microCov t w k j) := by
    intro t j k
    refine ae_eq_of_setIntegral_eq_meas (m := E.conditioning) μ hm _ _ (hSm t j k) (hSm t k j)
      fun A hA => ?_
    rw [← hcov t 0 A hA j k, ← hcov t 0 A hA k j]
    congr 1; funext w; ring
  have hall : ∀ᵐ w ∂μ, ∀ t j k, E.microCov t w j k = E.microCov t w k j :=
    ae_all_iff.2 fun t => ae_all_iff.2 fun j => ae_all_iff.2 fun k => h t j k
  filter_upwards [hall] with w hw t
  ext j k
  rw [Matrix.transpose_apply, hw t k j]

theorem variance_lower_bound (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA1 : Case1Assumption1 E μ) (c : Ω → Vec dz)
    (d : Ω → Fin τ → Vec dm) (hcd : Case1OrthogonalWeights E μ c d) :
    ∀ᵐ w ∂μ, case1Variance E μ w ≤ case1ClassVariance E μ c d w := by
  have hsym := microCov_symm E μ hA1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hVpd, ε, hε, hae, hr⟩ := hA1
  have hVs : (case1V E μ).transpose = case1V E μ := by
    have h := hVpd.1
    unfold Matrix.IsHermitian at h
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  filter_upwards [hsym, hae, hcd.2.2] with w hs ⟨hSe, hHe⟩ hortho
  have hWpos : ∀ t, ∀ x : Vec dm, x ≠ 0 → 0 < quadForm ((E.r t) • E.microCov t w) x := by
    intro t x hx
    rw [quadForm_smul_mat]
    exact mul_pos (hr t).1 (quad_pos_of_minEigenvalue _ ε hε (hSe t) x hx)
  have hHpos : ∀ x : Vec dγ, x ≠ 0 → 0 < quadForm (case1H E μ w) x :=
    fun x hx => quad_pos_of_minEigenvalue _ ε hε hHe x hx
  have key := min_variance_alg (case1V E μ) (case1G E μ) (case1K E μ) (case1KGradientMean E μ)
    (fun t => case1M E t w) (fun t => (E.r t) • E.microCov t w) hVs
    (isUnit_of_quad_pos _ hVpd.2) (quad_nonneg_of_pos _ hVpd.2)
    (fun t => by rw [Matrix.transpose_smul, hs t]) (fun t => isUnit_of_quad_pos _ (hWpos t))
    (fun t => quad_nonneg_of_pos _ (hWpos t)) (isUnit_of_quad_pos _ hHpos) (c w) (fun t => d w t)
    hortho
  unfold case1Variance case1ClassVariance
  simp only [quadForm_smul_mat] at key
  have e1 : case1h E μ = case1KGradientMean E μ -
      ((case1G E μ).transpose * (case1V E μ)⁻¹).mulVec (case1K E μ) := rfl
  rw [e1]
  unfold case1H
  linarith

end UnstructuredDemand.P2

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace UnstructuredDemand.P2K

open UnstructuredDemand.P7

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}

structure AggPack (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω) where
  N : Set (Vec dγ)
  kF : Vec dγ → Vec dMarket → Vec 1
  mF : Vec dγ → Vec dMarket → Vec dz
  Dk : ℕ → Ω → ℝ
  Dm : ℕ → Ω → ℝ
  Dt : Fin τ → Ω → ℝ
  hNΓ : N ⊆ E.Γ
  kFam : IIDFam μ E.marketState N E.γ0 kF Dk
  mFam : IIDFam μ E.marketState N E.γ0 mF Dm
  hk : ∀ i g w, E.marketK i g w = kF g (E.marketState i w) 0
  hm : ∀ i g w, E.aggregateMoment i g w = mF g (E.marketState i w)
  hmean0 : ∀ a, ∫ w, E.aggregateMoment 0 E.γ0 w a ∂μ = 0
  hDt : ∀ t, MemLp (Dt t) 2 μ
  goodT : ∀ᵐ w ∂μ, ∀ t, ContDiffOn ℝ 2 (fun g => E.microModel t g w) N ∧ ∀ g ∈ N,
    ‖E.microModel t g w‖ ≤ Dt t w ∧ ‖fderiv ℝ (fun g => E.microModel t g w) g‖ ≤ Dt t w ∧
      ‖fderiv ℝ (fderiv ℝ (fun g => E.microModel t g w)) g‖ ≤ Dt t w

lemma memLp_two_of_rpow4 {μ : Measure Ω} [IsProbabilityMeasure μ] (D : Ω → ℝ)
    (h : Integrable (fun w => Real.rpow |D w| 4) μ) : MemLp (fun w => |D w|) 2 μ := by
  have := memLp_abs_of_rpow' (μ := μ) D (by norm_num) h
  refine this.mono_exponent ?_
  rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
  exact ENNReal.ofReal_le_ofReal (by norm_num)

theorem aggPack (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA1 : Case1Assumption1 E μ) : Nonempty (AggPack E μ) := by
  obtain ⟨-, -, -, -, -, -, -, ⟨hξm, hind, hid, kFun, mFun, hfm, hrep⟩, hmean, -, -, -, -, -, -, -,
    ⟨N, hNo, hγN, hNΓ, ⟨Dk, hDk⟩, ⟨Dm, hDm⟩, ⟨Dt, hDt⟩⟩, -⟩ := hA1
  have hk : ∀ i g w, E.marketK i g w = (fun (g : Vec dγ) (x : Vec dMarket) (_ : Fin 1) => kFun g x)
      g (E.marketState i w) 0 := fun i g w => (hrep i g w).1
  have hm : ∀ i g w, E.aggregateMoment i g w = mFun g (E.marketState i w) := fun i g w =>
    (hrep i g w).2
  refine ⟨⟨N, fun g x _ => kFun g x, mFun, fun i w => |Dk i w|, fun i w => |Dm i w|,
    fun t w => |Dt t w|, hNΓ, ⟨hξm, hind, fun i => (hid i).symm, hNo, hγN,
      fun g hg => measurable_pi_lambda _ fun _ => (hfm g (hNΓ hg)).1, fun i => ?_,
      memLp_two_of_rpow4 _ (hDk 0).1⟩,
    ⟨hξm, hind, fun i => (hid i).symm, hNo, hγN, fun g hg => (hfm g (hNΓ hg)).2, fun i => ?_,
      memLp_two_of_rpow4 _ (hDm 0).1⟩, hk, hm, fun a => ?_,
    fun t => memLp_two_of_rpow4 _ (hDt t).1, ?_⟩⟩
  · filter_upwards [(hDk i).2] with w hw
    have hf : (fun g => fun _ : Fin 1 => E.marketK i g w) =
        fun g => (fun (g : Vec dγ) (x : Vec dMarket) (_ : Fin 1) => kFun g x) g (E.marketState i w) := by
      funext g j; exact hk i g w
    rw [hf] at hw
    refine ⟨hw.2.1, fun g hg => ⟨?_, (hw.2.2 g hg).2.1.trans (le_abs_self _),
      (hw.2.2 g hg).2.2.trans (le_abs_self _)⟩⟩
    have h1 := (hw.2.2 g hg).1
    have e : (fun _ : Fin 1 => E.marketK i g w) = fun _ => kFun g (E.marketState i w) :=
      funext fun _ => (hrep i g w).1
    simp only [e] at h1
    exact h1.trans (le_abs_self _)
  · filter_upwards [(hDm i).2] with w hw
    have hf : (fun g => E.aggregateMoment i g w) = fun g => mFun g (E.marketState i w) := by
      funext g; exact hm i g w
    rw [hf] at hw
    refine ⟨hw.2.1, fun g hg => ⟨?_, (hw.2.2 g hg).2.1.trans (le_abs_self _),
      (hw.2.2 g hg).2.2.trans (le_abs_self _)⟩⟩
    have h1 := (hw.2.2 g hg).1
    simp only [hm i g w] at h1
    exact h1.trans (le_abs_self _)
  · have := congrFun hmean a
    simpa [case1AggregateMean] using this
  · filter_upwards [ae_all_iff.2 fun t => (hDt t).2] with w hw t
    exact ⟨(hw t).2.1, fun g hg => ⟨((hw t).2.2 g hg).1.trans (le_abs_self _),
      ((hw t).2.2 g hg).2.1.trans (le_abs_self _), ((hw t).2.2 g hg).2.2.trans (le_abs_self _)⟩⟩

end UnstructuredDemand.P2K

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace UnstructuredDemand.P2K

open UnstructuredDemand.P7

lemma vecMean_range {d : ℕ} (x : ℕ → Vec d) (n : ℕ) (a : Fin d) :
    vecMean (fun i : Fin n => x i) a = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, x i a := by
  unfold vecMean
  rw [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, Fin.sum_univ_eq_sum_range (fun i => x i a)]

lemma scalarMean_range (x : ℕ → ℝ) (n : ℕ) :
    scalarMean (fun i : Fin n => x i) = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, x i := by
  unfold scalarMean
  rw [Fin.sum_univ_eq_sum_range x]

lemma matrixMean_range {p r : ℕ} (A : ℕ → Mat p r) (n : ℕ) (a : Fin p) (b : Fin r) :
    matrixMean (fun i : Fin n => A i) a b = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, A i a b := by
  unfold matrixMean
  rw [Matrix.smul_apply, smul_eq_mul]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range (fun i => A i a b)]
  exact Matrix.sum_apply a b _ _

lemma partial_lip {d : ℕ} (F : Vec d → ℝ) (B : Set (Vec d)) (hBc : Convex ℝ B)
    (hF2 : ∀ l, ∀ g ∈ B, DifferentiableAt ℝ (fun g => fderiv ℝ F g (Pi.single l 1)) g)
    {L : ℝ} (hL : 0 ≤ L)
    (hH : ∀ g ∈ B, ∀ l m, |fderiv ℝ (fun g => fderiv ℝ F g (Pi.single l 1)) g (Pi.single m 1)| ≤ L)
    {a x : Vec d} (ha : a ∈ B) (hx : x ∈ B) (l : Fin d) :
    |fderiv ℝ F x (Pi.single l 1) - fderiv ℝ F a (Pi.single l 1)| ≤ d * L * ‖x - a‖ := by
  have := hBc.norm_image_sub_le_of_norm_fderiv_le (𝕜 := ℝ)
    (f := fun g => fderiv ℝ F g (Pi.single l 1)) (fun g hg => hF2 l g hg)
    (fun g hg => clm_norm_le_of_entries _ hL fun m => hH g hg l m) ha hx
  simpa [Real.norm_eq_abs] using this

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

lemma TP.congr_wp1 {Y Z : ℕ → Ω → ℝ} (hY : TP μ Y)
    (h : WithProbabilityOne μ (fun n w => Y n w = Z n w)) : TP μ Z := by
  rw [TP_iff_wp1] at hY ⊢
  intro ε hε
  refine wp1_mono (fun n w hw => ?_) (wp1_and h (hY ε hε))
  rw [← hw.1]; exact hw.2

lemma TP.of_norm {d : ℕ} {γHat : ℕ → Ω → Vec d} {γ0 : Vec d}
    (hγ : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖γHat n w - γ0‖ < δ)) :
    TP μ (fun n w => ‖γHat n w - γ0‖) := by
  rw [TP_iff_wp1]
  intro ε hε
  refine wp1_mono (fun n w hw => ?_) (hγ ε hε)
  rwa [abs_of_nonneg (norm_nonneg _)]

end UnstructuredDemand.P2K

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace UnstructuredDemand.P2K

open UnstructuredDemand.P7

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
variable {E : Case1Experiment Ω dγ dz dm dMarket τ} {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace AggPack

lemma avg_eq (P : AggPack E μ) (n : ℕ) (g : Vec dγ) (w : Ω) (a : Fin dz) :
    aggregateAverage E n g w a = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, P.mF g (E.marketState i w) a := by
  unfold aggregateAverage
  rw [vecMean_range (fun i => E.aggregateMoment i g w) n a]
  simp only [P.hm]

lemma kavg_eq (P : AggPack E μ) (n : ℕ) (g : Vec dγ) (w : Ω) :
    kAverage E n g w = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, P.kF g (E.marketState i w) 0 := by
  unfold kAverage
  rw [scalarMean_range (fun i => E.marketK i g w) n]
  simp only [P.hk]

lemma mean0 (P : AggPack E μ) (a : Fin dz) : ∫ w, P.mF E.γ0 (E.marketState 0 w) a ∂μ = 0 := by
  have := P.hmean0 a; simpa only [P.hm] using this

lemma V_eq (P : AggPack E μ) (a b : Fin dz) :
    case1V E μ a b = ∫ w, P.mF E.γ0 (E.marketState 0 w) a * P.mF E.γ0 (E.marketState 0 w) b ∂μ := by
  unfold case1V case1AggregateMean
  simp only [P.hm]
  rw [P.mean0 a, P.mean0 b]
  simp

lemma K_eq (P : AggPack E μ) (a : Fin dz) :
    case1K E μ a = ∫ w, P.kF E.γ0 (E.marketState 0 w) 0 * P.mF E.γ0 (E.marketState 0 w) a ∂μ := by
  unfold case1K
  simp only [P.hm, P.hk]

lemma kappa_eq (P : AggPack E μ) :
    case1Kappa0 E μ = ∫ w, P.kF E.γ0 (E.marketState 0 w) 0 ∂μ := by
  unfold case1Kappa0; simp only [P.hk]

section hat
variable (P : AggPack E μ)
  (hγ : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖E.γHat n w - E.γ0‖ < δ))
include P hγ

theorem tp_avg (a : Fin dz) : TP μ (fun n w => aggregateAverage E n (E.γHat n w) w a) := by
  have h := P.mFam.value a E.γHat hγ
  rw [P.mean0 a] at h
  refine h.congr (Eventually.of_forall fun n w => ?_)
  rw [P.avg_eq]; ring

theorem tp_kavg : TP μ (fun n w => kAverage E n (E.γHat n w) w - case1Kappa0 E μ) := by
  have h := P.kFam.value 0 E.γHat hγ
  rw [← P.kappa_eq] at h
  refine h.congr (Eventually.of_forall fun n w => ?_)
  rw [P.kavg_eq]

theorem tp_VHat (a b : Fin dz) :
    TP μ (fun n w => case1VHat E n w a b - case1V E μ a b) := by
  have h1 := P.mFam.prod_value P.mFam a b E.γHat hγ
  have h2 := (P.tp_avg hγ a).mul_BP (P.tp_avg hγ b).bp
  refine (h1.sub h2).congr (Eventually.of_forall fun n w => ?_)
  unfold case1VHat
  rw [Matrix.sub_apply, matrixMean_range (fun i => outer (E.aggregateMoment i (E.γHat n w) w)
    (E.aggregateMoment i (E.γHat n w) w)) n a b, P.V_eq]
  simp only [outer, P.hm]
  ring

theorem tp_KHat (a : Fin dz) :
    TP μ (fun n w => case1KHat E n w a - case1K E μ a) := by
  have h1 := P.kFam.prod_value P.mFam 0 a E.γHat hγ
  have hk : BP μ (fun n w => kAverage E n (E.γHat n w) w) := by
    have := (P.tp_kavg hγ).bp.add (BP.det (C := |case1Kappa0 E μ|)
      (Eventually.of_forall fun _ => le_rfl) (μ := μ))
    refine this.congr (Eventually.of_forall fun n w => ?_)
    ring
  have h2 := hk.mul_TP (P.tp_avg hγ a)
  refine (h1.sub h2).congr (Eventually.of_forall fun n w => ?_)
  unfold case1KHat
  rw [Pi.sub_apply, vecMean_range (fun i => E.marketK i (E.γHat n w) w •
    E.aggregateMoment i (E.γHat n w) w) n a, Pi.smul_apply, smul_eq_mul, P.K_eq]
  simp only [Pi.smul_apply, smul_eq_mul, P.hm, P.hk]
  ring

lemma ev_ball : ∃ r > 0, Metric.ball E.γ0 r ⊆ P.N ∧
    WithProbabilityOne μ (fun n w => ‖E.γHat n w - E.γ0‖ < r ∧
      (∀ i, ContDiffOn ℝ 2 (fun g => P.kF g (E.marketState i w)) P.N) ∧
      (∀ i, ContDiffOn ℝ 2 (fun g => P.mF g (E.marketState i w)) P.N)) := by
  obtain ⟨r, hr, hrN⟩ := Metric.isOpen_iff.1 P.kFam.hN E.γ0 P.kFam.hγ0
  refine ⟨r, hr, hrN, wp1_mono (fun n w h => ⟨h.1, h.2.1, h.2.2⟩)
    (wp1_and (hγ r hr) (wp1_and (wp1_ae (P.kFam.goodAll.mono fun w hw i => (hw i).1))
      (wp1_ae (P.mFam.goodAll.mono fun w hw i => (hw i).1))))⟩

lemma dq_jac {q : ℕ} (f : Vec dγ → Vec dMarket → Vec q) (x : Vec dMarket)
    (hx : ContDiffOn ℝ 2 (fun g => f g x) P.N) (g : Vec dγ) (hg : g ∈ P.N) (a : Fin q) (l : Fin dγ) :
    fderiv ℝ (fun g => f g x) g (Pi.single l 1) a = dq P.N (fun g x => f g x a) g l x := by
  rw [dq_first P.N P.kFam.hN f x hx a g hg l]
  have hd := (hx.contDiffAt (P.kFam.hN.mem_nhds hg)).differentiableAt
    (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  rw [fderiv_comp_apply' _ g hd]

theorem tp_GHat (a : Fin dz) (l : Fin dγ) :
    TP μ (fun n w => case1GHat E n w a l - case1G E μ a l) := by
  have h := P.mFam.partial_dq a l E.γHat hγ
  have hint : ∫ ω, dq P.N (fun g x => P.mF g x a) E.γ0 l (E.marketState 0 ω) ∂μ = case1G E μ a l := by
    unfold case1G
    refine integral_congr_ae ?_
    filter_upwards [P.mFam.good 0] with ω hω
    simp only [jacobian]
    have hf : (fun g => E.aggregateMoment 0 g ω) = fun g => P.mF g (E.marketState 0 ω) := by
      funext g; exact P.hm 0 g ω
    rw [hf, P.dq_jac hγ P.mF _ hω.1 E.γ0 P.mFam.hγ0 a l]
  rw [hint] at h
  obtain ⟨r, hr, hrN, hev⟩ := P.ev_ball hγ
  refine h.congr_wp1 (wp1_mono (fun n w hw => ?_) hev)
  have hγN : E.γHat n w ∈ P.N := hrN (by rw [Metric.mem_ball, dist_eq_norm]; exact hw.1)
  unfold case1GHat
  rw [matrixMean_range (fun i => jacobian (fun g => E.aggregateMoment i g w) (E.γHat n w)) n a l]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [jacobian]
  have hf : (fun g => E.aggregateMoment i g w) = fun g => P.mF g (E.marketState i w) := by
    funext g; exact P.hm i g w
  rw [hf, P.dq_jac hγ P.mF _ (hw.2.2 i) _ hγN a l]

theorem tp_KGradHat (l : Fin dγ) :
    TP μ (fun n w => case1KGradHat E n w l - case1KGradientMean E μ l) := by
  have h := P.kFam.partial_dq 0 l E.γHat hγ
  have hint : ∫ ω, dq P.N (fun g x => P.kF g x 0) E.γ0 l (E.marketState 0 ω) ∂μ =
      case1KGradientMean E μ l := by
    unfold case1KGradientMean
    refine integral_congr_ae ?_
    filter_upwards [P.kFam.good 0] with ω hω
    simp only [gradient]
    have hf : (fun g => E.marketK 0 g ω) = fun g => P.kF g (E.marketState 0 ω) 0 := by
      funext g; exact P.hk 0 g ω
    rw [hf, ← P.dq_jac hγ P.kF _ hω.1 E.γ0 P.kFam.hγ0 0 l]
    have hd := (hω.1.contDiffAt (P.kFam.hN.mem_nhds P.kFam.hγ0)).differentiableAt
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
    rw [fderiv_comp_apply' _ _ hd]
  rw [hint] at h
  obtain ⟨r, hr, hrN, hev⟩ := P.ev_ball hγ
  refine h.congr_wp1 (wp1_mono (fun n w hw => ?_) hev)
  have hγN : E.γHat n w ∈ P.N := hrN (by rw [Metric.mem_ball, dist_eq_norm]; exact hw.1)
  unfold case1KGradHat
  rw [vecMean_range (fun i => gradient (fun g => E.marketK i g w) (E.γHat n w)) n l]
  congr 2
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [gradient]
  have hf : (fun g => E.marketK i g w) = fun g => P.kF g (E.marketState i w) 0 := by
    funext g; exact P.hk i g w
  have hd := ((hw.2.1 i).contDiffAt (P.kFam.hN.mem_nhds hγN)).differentiableAt
    (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  rw [hf, fderiv_comp_apply' _ _ hd, P.dq_jac hγ P.kF _ (hw.2.1 i) _ hγN 0 l]

end hat

end AggPack

end UnstructuredDemand.P2K

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace UnstructuredDemand.P2K

open UnstructuredDemand.P7

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
variable {E : Case1Experiment Ω dγ dz dm dMarket τ} {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace AggPack

noncomputable def Mt (P : AggPack E μ) (t : Fin τ) (w : Ω) : Mat dm dγ :=
  fun a l => dq P.N (fun g w => E.microModel t g w a) E.γ0 l w

lemma Mt_eq (P : AggPack E μ) {t : Fin τ} {w : Ω}
    (hw : ContDiffOn ℝ 2 (fun g => E.microModel t g w) P.N) : P.Mt t w = case1M E t w := by
  funext a l
  unfold Mt case1M jacobian
  rw [dq_first P.N P.kFam.hN (fun g w => E.microModel t g w) w hw a E.γ0 P.kFam.hγ0 l]
  have hd := (hw.contDiffAt (P.kFam.hN.mem_nhds P.kFam.hγ0)).differentiableAt
    (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  rw [fderiv_comp_apply' _ _ hd]

lemma Mt_ae (P : AggPack E μ) : ∀ᵐ w ∂μ, ∀ t, P.Mt t w = case1M E t w :=
  P.goodT.mono fun _ hw t => P.Mt_eq (hw t).1

lemma Mt_meas (P : AggPack E μ) (hA1 : Case1Assumption1 E μ) (t : Fin τ) (a : Fin dm)
    (l : Fin dγ) : Measurable[E.conditioning] (fun w => P.Mt t w a l) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hmod, -⟩ := hA1
  exact @measurable_dq Ω E.conditioning dγ P.N (fun g w => E.microModel t g w a)
    (fun g hg => (measurable_pi_apply a).comp (hmod t g (P.hNΓ hg))) E.γ0 P.kFam.hγ0 l

section hat
variable (P : AggPack E μ)
  (hγ : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖E.γHat n w - E.γ0‖ < δ))
include P hγ

theorem tp_MHat (t : Fin τ) (a : Fin dm) (l : Fin dγ) :
    TP μ (fun n w => case1MHat E n t w a l - P.Mt t w a l) := by
  obtain ⟨r, hr, hrN⟩ := Metric.isOpen_iff.1 P.kFam.hN E.γ0 P.kFam.hγ0
  have hD : BP μ (fun _ w => P.Dt t w) := BP.single (P.hDt t).aestronglyMeasurable.aemeasurable
  have hY := hD.mul_TP (TP.of_norm hγ)
  refine hY.of_le_wp1 (C := dγ) (by positivity)
    (wp1_mono (fun n w hw => ?_) (wp1_and (hγ r hr) (wp1_ae P.goodT)))
  obtain ⟨he, hg⟩ := hw
  obtain ⟨hC2, hb⟩ := hg t
  have hB : ∀ x ∈ Metric.ball E.γ0 r, x ∈ P.N := fun x hx => hrN hx
  have hγN : E.γHat n w ∈ Metric.ball E.γ0 r := by rw [Metric.mem_ball, dist_eq_norm]; exact he
  have h0 : E.γ0 ∈ Metric.ball E.γ0 r := Metric.mem_ball_self hr
  have hL : 0 ≤ P.Dt t w := (norm_nonneg _).trans (hb E.γ0 P.kFam.hγ0).1
  have := partial_lip (fun g => E.microModel t g w a) (Metric.ball E.γ0 r) (convex_ball _ _)
    (fun l g hg => (second_partial _ P.N P.kFam.hN hC2 g (hB g hg) a l l).1) hL
    (fun g hg l m => (abs_second_le _ P.N P.kFam.hN hC2 g (hB g hg) a l m).trans
      (hb g (hB g hg)).2.2) h0 hγN l
  have hd1 := (hC2.contDiffAt (P.kFam.hN.mem_nhds (hB _ hγN))).differentiableAt
    (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have hd0 := (hC2.contDiffAt (P.kFam.hN.mem_nhds P.kFam.hγ0)).differentiableAt
    (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  rw [fderiv_comp_apply' _ _ hd1, fderiv_comp_apply' _ _ hd0] at this
  rw [show P.Mt t w a l = case1M E t w a l from congrFun (congrFun (P.Mt_eq hC2) a) l]
  unfold case1MHat case1M jacobian
  rw [abs_of_nonneg (mul_nonneg hL (norm_nonneg _)), ← mul_assoc]
  exact this

end hat

end AggPack

end UnstructuredDemand.P2K

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace UnstructuredDemand.P2K

open UnstructuredDemand.P7

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
variable {E : Case1Experiment Ω dγ dz dm dMarket τ} {μ : Measure Ω} [IsProbabilityMeasure μ]

namespace AggPack

theorem tight_m (P : AggPack E μ) (a : Fin dz) :
    BP μ (fun n w => Real.sqrt n * aggregateAverage E n E.γ0 w a) := by
  refine (P.mFam.tight a (P.mean0 a)).congr (Eventually.of_forall fun n w => ?_)
  rw [P.avg_eq]

section hat
variable (P : AggPack E μ)
  (hγ : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖E.γHat n w - E.γ0‖ < δ))
  (hγ2 : TP μ (fun n w => Real.sqrt n * ‖E.γHat n w - E.γ0‖ ^ 2))
include P hγ hγ2

theorem tay_k : TP μ (fun n w => Real.sqrt n * (kAverage E n (E.γHat n w) w -
    kAverage E n E.γ0 w - ∑ l, (E.γHat n w - E.γ0) l * case1KGradHat E n w l)) := by
  refine (P.kFam.taylor 0 E.γHat hγ hγ2).congr (Eventually.of_forall fun n w => ?_)
  have hs : ∀ l, case1KGradHat E n w l = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      fderiv ℝ (fun g => P.kF g (E.marketState i w) 0) (E.γHat n w) (Pi.single l 1) := by
    intro l
    unfold case1KGradHat
    rw [vecMean_range (fun i => gradient (fun g => E.marketK i g w) (E.γHat n w)) n l]
    simp only [gradient, P.hk]
  rw [P.kavg_eq, P.kavg_eq]
  simp only [hs]

theorem tay_m (a : Fin dz) : TP μ (fun n w => Real.sqrt n * (aggregateAverage E n (E.γHat n w) w a -
    aggregateAverage E n E.γ0 w a - ∑ l, (E.γHat n w - E.γ0) l * case1GHat E n w a l)) := by
  obtain ⟨r, hr, hrN, hev⟩ := P.ev_ball hγ
  refine (P.mFam.taylor a E.γHat hγ hγ2).congr_wp1 (wp1_mono (fun n w hw => ?_) hev)
  have hγN : E.γHat n w ∈ P.N := hrN (by rw [Metric.mem_ball, dist_eq_norm]; exact hw.1)
  have hs : ∀ l, case1GHat E n w a l = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      fderiv ℝ (fun g => P.mF g (E.marketState i w) a) (E.γHat n w) (Pi.single l 1) := by
    intro l
    unfold case1GHat
    rw [matrixMean_range (fun i => jacobian (fun g => E.aggregateMoment i g w) (E.γHat n w)) n a l]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [jacobian]
    have hf : (fun g => E.aggregateMoment i g w) = fun g => P.mF g (E.marketState i w) := by
      funext g; exact P.hm i g w
    have hd := ((hw.2.2 i).contDiffAt (P.kFam.hN.mem_nhds hγN)).differentiableAt
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
    rw [hf, fderiv_comp_apply' _ _ hd]
  rw [P.avg_eq, P.avg_eq]
  simp only [hs]

theorem tay_t (t : Fin τ) (j : Fin dm) : TP μ (fun n w => Real.sqrt n *
    (E.microModel t (E.γHat n w) w j - E.microModel t E.γ0 w j -
      ∑ l, (E.γHat n w - E.γ0) l * case1MHat E n t w j l)) := by
  obtain ⟨r, hr, hrN⟩ := Metric.isOpen_iff.1 P.kFam.hN E.γ0 P.kFam.hγ0
  have hD : BP μ (fun _ w => P.Dt t w) := BP.single (P.hDt t).aestronglyMeasurable.aemeasurable
  have hY := hD.mul_TP hγ2
  refine hY.of_le_wp1 (C := dγ * dγ) (by positivity)
    (wp1_mono (fun n w hw => ?_) (wp1_and (hγ r hr) (wp1_ae P.goodT)))
  obtain ⟨he, hg⟩ := hw
  obtain ⟨hC2, hb⟩ := hg t
  have hB : ∀ x ∈ Metric.ball E.γ0 r, x ∈ P.N := fun x hx => hrN hx
  have hγN : E.γHat n w ∈ Metric.ball E.γ0 r := by rw [Metric.mem_ball, dist_eq_norm]; exact he
  have h0 : E.γ0 ∈ Metric.ball E.γ0 r := Metric.mem_ball_self hr
  have hL : 0 ≤ P.Dt t w := (norm_nonneg _).trans (hb E.γ0 P.kFam.hγ0).1
  have hdF : ∀ g ∈ Metric.ball E.γ0 r, DifferentiableAt ℝ (fun g => E.microModel t g w) g :=
    fun g hg => (hC2.contDiffAt (P.kFam.hN.mem_nhds (hB g hg))).differentiableAt
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have := taylor2 (fun g => E.microModel t g w j) (Metric.ball E.γ0 r) Metric.isOpen_ball
    (convex_ball _ _) (fun g hg => differentiableAt_pi.1 (hdF g hg) j)
    (fun l g hg => (second_partial _ P.N P.kFam.hN hC2 g (hB g hg) j l l).1) hL
    (fun g hg l m => (abs_second_le _ P.N P.kFam.hN hC2 g (hB g hg) j l m).trans
      (hb g (hB g hg)).2.2) hγN h0
  simp only [fderiv_comp_apply' (fun g => E.microModel t g w) _ (hdF _ hγN) j] at this
  have hsq : ‖E.γ0 - E.γHat n w‖ = ‖E.γHat n w - E.γ0‖ := norm_sub_rev _ _
  rw [hsq] at this
  have heq : E.microModel t (E.γHat n w) w j - E.microModel t E.γ0 w j -
      ∑ l, (E.γHat n w - E.γ0) l * case1MHat E n t w j l =
      -(E.microModel t E.γ0 w j - E.microModel t (E.γHat n w) w j -
        ∑ l, (E.γ0 l - E.γHat n w l) *
          fderiv ℝ (fun g => E.microModel t g w) (E.γHat n w) (Pi.single l 1) j) := by
    unfold case1MHat jacobian
    simp only [Pi.sub_apply]
    have : ∀ l, (E.γ0 l - E.γHat n w l) *
        fderiv ℝ (fun g => E.microModel t g w) (E.γHat n w) (Pi.single l 1) j =
        -((E.γHat n w l - E.γ0 l) *
          fderiv ℝ (fun g => E.microModel t g w) (E.γHat n w) (Pi.single l 1) j) := fun l => by ring
    rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_neg_distrib]
    ring
  rw [heq, abs_mul, abs_neg, abs_of_nonneg (Real.sqrt_nonneg _),
    abs_of_nonneg (mul_nonneg hL (mul_nonneg (Real.sqrt_nonneg _) (sq_nonneg _)))]
  calc Real.sqrt n * |_| ≤ Real.sqrt n * (dγ * (dγ * P.Dt t w) * ‖E.γHat n w - E.γ0‖ ^ 2) :=
        mul_le_mul_of_nonneg_left this (Real.sqrt_nonneg _)
    _ = dγ * dγ * (P.Dt t w * (Real.sqrt n * ‖E.γHat n w - E.γ0‖ ^ 2)) := by ring

end hat

end AggPack

end UnstructuredDemand.P2K

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace UnstructuredDemand.P2K

abbrev P2 (p q : ℕ) := Fin p → Fin q → ℝ

def toM {p q : ℕ} (x : P2 p q) : Mat p q := x

@[fun_prop] lemma continuous_toM {p q : ℕ} : Continuous (toM : P2 p q → Mat p q) := continuous_id

noncomputable def minv {k : ℕ} (A : P2 k k) : P2 k k := ((toM A)⁻¹ : Mat k k)

lemma minv_apply {k : ℕ} (A : P2 k k) (i j : Fin k) :
    minv A i j = (toM A).det⁻¹ * (toM A).adjugate i j := by
  have : minv A = ((toM A)⁻¹ : Mat k k) := rfl
  rw [this, Matrix.inv_def, Ring.inverse_eq_inv']
  rfl

lemma measurable_minv {k : ℕ} : Measurable (minv : P2 k k → P2 k k) := by
  refine measurable_pi_lambda _ fun i => measurable_pi_lambda _ fun j => ?_
  simp only [minv_apply]
  have h1 : Continuous (fun A : P2 k k => (toM A).det) := by fun_prop
  have h2 : Continuous (fun A : P2 k k => (toM A).adjugate i j) :=
    ((continuous_toM.matrix_adjugate).matrix_elem i j)
  exact (measurable_inv.comp h1.measurable).mul h2.measurable

lemma minv_ca {k : ℕ} (A : P2 k k) (h : (toM A).det ≠ 0) : ContinuousAt minv A := by
  have hi : ContinuousAt Ring.inverse (toM A).det := by
    rw [Ring.inverse_eq_inv']; exact continuousAt_inv₀ h
  have := (continuousAt_matrix_inv (toM A) hi).comp continuous_toM.continuousAt
  exact this

variable {dz dγ dm τ : ℕ}

abbrev ZT (dz dγ dm τ : ℕ) :=
  P2 dz dz × P2 dz dγ × Vec dz × Vec dγ × (Fin τ → P2 dm dγ) × (Fin τ → P2 dm dm)

abbrev OutT (dz dm τ : ℕ) := Vec dz × (Fin τ → Vec dm) × ℝ

instance bsA : BorelSpace ((Fin τ → P2 dm dγ) × (Fin τ → P2 dm dm)) := Prod.borelSpace
instance bsB : BorelSpace (Vec dγ × (Fin τ → P2 dm dγ) × (Fin τ → P2 dm dm)) := Prod.borelSpace
instance bsC : BorelSpace (Vec dz × Vec dγ × (Fin τ → P2 dm dγ) × (Fin τ → P2 dm dm)) :=
  Prod.borelSpace
instance bsD : BorelSpace (P2 dz dγ × Vec dz × Vec dγ × (Fin τ → P2 dm dγ) ×
  (Fin τ → P2 dm dm)) := Prod.borelSpace
instance bsZ : BorelSpace (ZT dz dγ dm τ) := Prod.borelSpace
instance bsE : BorelSpace (P2 dz dz × (Fin τ → P2 dm dm)) := Prod.borelSpace
instance bsF : BorelSpace (ZT dz dγ dm τ × P2 dz dz × (Fin τ → P2 dm dm)) := Prod.borelSpace
instance bsG : BorelSpace ((Fin τ → P2 dm dm) × P2 dγ dγ) := Prod.borelSpace
instance bsH : BorelSpace (P2 dz dz × (Fin τ → P2 dm dm) × P2 dγ dγ) := Prod.borelSpace
instance bsI : BorelSpace (ZT dz dγ dm τ × P2 dz dz × (Fin τ → P2 dm dm) × P2 dγ dγ) :=
  Prod.borelSpace
instance bsO1 : BorelSpace ((Fin τ → Vec dm) × ℝ) := Prod.borelSpace
instance bsO : BorelSpace (OutT dz dm τ) := Prod.borelSpace
instance bsJ : BorelSpace (ZT dz dγ dm τ × P2 dz dz) := Prod.borelSpace

noncomputable def HΦ (x : ZT dz dγ dm τ × P2 dz dz × (Fin τ → P2 dm dm)) : P2 dγ dγ :=
  (toM x.1.2.1).transpose * toM x.2.1 * toM x.1.2.1 +
    ∑ t, (toM (x.1.2.2.2.2.1 t)).transpose * toM (x.2.2 t) * toM (x.1.2.2.2.2.1 t)

noncomputable def hΦ (x : ZT dz dγ dm τ × P2 dz dz) : Vec dγ :=
  x.1.2.2.2.1 - Matrix.mulVec ((toM x.1.2.1).transpose * toM x.2) x.1.2.2.1

noncomputable def OΦ (x : ZT dz dγ dm τ × P2 dz dz × (Fin τ → P2 dm dm) × P2 dγ dγ) :
    OutT dz dm τ :=
  (Matrix.mulVec (toM x.2.1) (x.1.2.2.1 +
      Matrix.mulVec (toM x.1.2.1 * toM x.2.2.2) (hΦ (x.1, x.2.1))),
    fun t => Matrix.mulVec (toM (x.2.2.1 t) * toM (x.1.2.2.2.2.1 t) * toM x.2.2.2)
      (hΦ (x.1, x.2.1)),
    (toM (HΦ (x.1, x.2.1, x.2.2.1))).det)

lemma continuous_HΦ : Continuous (HΦ : ZT dz dγ dm τ × P2 dz dz × (Fin τ → P2 dm dm) → P2 dγ dγ) := by
  unfold HΦ; fun_prop

lemma continuous_hΦ : Continuous (hΦ : ZT dz dγ dm τ × P2 dz dz → Vec dγ) := by
  unfold hΦ; fun_prop

lemma continuous_OΦ : Continuous (OΦ : ZT dz dγ dm τ × P2 dz dz × (Fin τ → P2 dm dm) × P2 dγ dγ →
    OutT dz dm τ) := by
  have h1 := continuous_hΦ (dz := dz) (dγ := dγ) (dm := dm) (τ := τ)
  have h2 := continuous_HΦ (dz := dz) (dγ := dγ) (dm := dm) (τ := τ)
  unfold OΦ
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ ?_)
  · have : Continuous (fun x : ZT dz dγ dm τ × P2 dz dz × (Fin τ → P2 dm dm) × P2 dγ dγ =>
        hΦ (x.1, x.2.1)) := h1.comp (by fun_prop)
    fun_prop
  · have : Continuous (fun x : ZT dz dγ dm τ × P2 dz dz × (Fin τ → P2 dm dm) × P2 dγ dγ =>
        hΦ (x.1, x.2.1)) := h1.comp (by fun_prop)
    fun_prop
  · have : Continuous (fun x : ZT dz dγ dm τ × P2 dz dz × (Fin τ → P2 dm dm) × P2 dγ dγ =>
        HΦ (x.1, x.2.1, x.2.2.1)) := h2.comp (by fun_prop)
    fun_prop

noncomputable def ιΦ (z : ZT dz dγ dm τ) : ZT dz dγ dm τ × P2 dz dz × (Fin τ → P2 dm dm) × P2 dγ dγ :=
  (z, minv z.1, fun t => minv (z.2.2.2.2.2 t),
    minv (HΦ (z, minv z.1, fun t => minv (z.2.2.2.2.2 t))))

noncomputable def Ψ (z : ZT dz dγ dm τ) : OutT dz dm τ := OΦ (ιΦ z)

noncomputable def Hz (z : ZT dz dγ dm τ) : P2 dγ dγ :=
  HΦ (z, minv z.1, fun t => minv (z.2.2.2.2.2 t))

lemma measurable_ιΦ : Measurable (ιΦ : ZT dz dγ dm τ → _) := by
  have hW : Measurable (fun z : ZT dz dγ dm τ => fun t => minv (z.2.2.2.2.2 t)) :=
    measurable_pi_lambda _ fun t => measurable_minv.comp ((measurable_pi_apply t).comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        measurable_snd)))))
  have hV : Measurable (fun z : ZT dz dγ dm τ => minv z.1) := measurable_minv.comp measurable_fst
  have hH : Measurable (fun z : ZT dz dγ dm τ => HΦ (z, minv z.1, fun t => minv (z.2.2.2.2.2 t))) :=
    continuous_HΦ.measurable.comp (measurable_id.prodMk (hV.prodMk hW))
  exact measurable_id.prodMk (hV.prodMk (hW.prodMk (measurable_minv.comp hH)))

lemma measurable_Ψ : Measurable (Ψ : ZT dz dγ dm τ → OutT dz dm τ) :=
  continuous_OΦ.measurable.comp measurable_ιΦ

lemma measurable_Hz : Measurable (Hz : ZT dz dγ dm τ → P2 dγ dγ) := by
  have hW : Measurable (fun z : ZT dz dγ dm τ => fun t => minv (z.2.2.2.2.2 t)) :=
    measurable_pi_lambda _ fun t => measurable_minv.comp ((measurable_pi_apply t).comp
      (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp
        measurable_snd)))))
  exact continuous_HΦ.measurable.comp (measurable_id.prodMk
    ((measurable_minv.comp measurable_fst).prodMk hW))

lemma Hz_ca (z : ZT dz dγ dm τ) (hV : (toM z.1).det ≠ 0)
    (hW : ∀ t, (toM (z.2.2.2.2.2 t)).det ≠ 0) : ContinuousAt Hz z := by
  have hWc : ContinuousAt (fun z : ZT dz dγ dm τ => fun t => minv (z.2.2.2.2.2 t)) z := by
    refine continuousAt_pi.2 fun t => ?_
    have h1 : ContinuousAt (fun y : ZT dz dγ dm τ => y.2.2.2.2.2 t) z := by fun_prop
    exact ContinuousAt.comp (g := minv) (minv_ca _ (hW t)) h1
  have hVc : ContinuousAt (fun z : ZT dz dγ dm τ => minv z.1) z := by
    have h1 : ContinuousAt (fun y : ZT dz dγ dm τ => y.1) z := by fun_prop
    exact ContinuousAt.comp (g := minv) (minv_ca _ hV) h1
  exact continuous_HΦ.continuousAt.comp (continuousAt_id.prodMk (hVc.prodMk hWc))

lemma Ψ_ca (z : ZT dz dγ dm τ) (hV : (toM z.1).det ≠ 0)
    (hW : ∀ t, (toM (z.2.2.2.2.2 t)).det ≠ 0) (hH : (toM (Hz z)).det ≠ 0) : ContinuousAt Ψ z := by
  have hWc : ContinuousAt (fun z : ZT dz dγ dm τ => fun t => minv (z.2.2.2.2.2 t)) z := by
    refine continuousAt_pi.2 fun t => ?_
    have h1 : ContinuousAt (fun y : ZT dz dγ dm τ => y.2.2.2.2.2 t) z := by fun_prop
    exact ContinuousAt.comp (g := minv) (minv_ca _ (hW t)) h1
  have hVc : ContinuousAt (fun z : ZT dz dγ dm τ => minv z.1) z := by
    have h1 : ContinuousAt (fun y : ZT dz dγ dm τ => y.1) z := by fun_prop
    exact ContinuousAt.comp (g := minv) (minv_ca _ hV) h1
  have hHc : ContinuousAt (fun z : ZT dz dγ dm τ => minv (Hz z)) z :=
    ContinuousAt.comp (g := minv) (minv_ca _ hH) (Hz_ca z hV hW)
  exact continuous_OΦ.continuousAt.comp (continuousAt_id.prodMk (hVc.prodMk (hWc.prodMk hHc)))

lemma orth_alg (z : ZT dz dγ dm τ) (hH : IsUnit (toM (Hz z)).det) :
    z.2.2.2.1 - Matrix.mulVec (toM z.2.1).transpose (Ψ z).1 -
      ∑ t, Matrix.mulVec (toM (z.2.2.2.2.1 t)).transpose ((Ψ z).2.1 t) = 0 := by
  set V := toM z.1
  set G := toM z.2.1
  set iV : Mat dz dz := minv z.1
  set iW : Fin τ → Mat dm dm := fun t => minv (z.2.2.2.2.2 t)
  set M : Fin τ → Mat dm dγ := fun t => toM (z.2.2.2.2.1 t)
  set H : Mat dγ dγ := toM (Hz z)
  set h : Vec dγ := hΦ (z, minv z.1)
  have hHdef : H = G.transpose * iV * G + ∑ t, (M t).transpose * iW t * M t := rfl
  have hhdef : h = z.2.2.2.1 - Matrix.mulVec (G.transpose * iV) z.2.2.1 := rfl
  have hc : (Ψ z).1 = Matrix.mulVec iV (z.2.2.1 + Matrix.mulVec (G * H⁻¹) h) := rfl
  have hd : ∀ t, (Ψ z).2.1 t = Matrix.mulVec (iW t * M t * H⁻¹) h := fun t => rfl
  rw [hc]
  simp only [hd]
  have hsum : ∑ t, Matrix.mulVec (M t).transpose (Matrix.mulVec (iW t * M t * H⁻¹) h) =
      Matrix.mulVec ((∑ t, (M t).transpose * iW t * M t) * H⁻¹) h := by
    rw [Matrix.sum_mul, Matrix.sum_mulVec]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
  have hsum' : ∑ t, Matrix.mulVec (toM (z.2.2.2.2.1 t)).transpose
      (Matrix.mulVec (iW t * M t * H⁻¹) h) =
      Matrix.mulVec ((∑ t, (M t).transpose * iW t * M t) * H⁻¹) h := hsum
  rw [hsum']
  have hHH' : (G.transpose * iV * G + ∑ t, (M t).transpose * iW t * M t) * H⁻¹ = 1 := by
    rw [← hHdef]; exact Matrix.mul_nonsing_inv _ hH
  have key : Matrix.mulVec G.transpose (Matrix.mulVec iV (z.2.2.1 + Matrix.mulVec (G * H⁻¹) h)) +
      Matrix.mulVec ((∑ t, (M t).transpose * iW t * M t) * H⁻¹) h =
      Matrix.mulVec (G.transpose * iV) z.2.2.1 + h := by
    calc _ = Matrix.mulVec (G.transpose * iV) z.2.2.1 +
          Matrix.mulVec ((G.transpose * iV * G + ∑ t, (M t).transpose * iW t * M t) * H⁻¹) h := by
          simp only [Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.add_mul, Matrix.add_mulVec,
            Matrix.mul_assoc]
          abel
      _ = _ := by rw [hHH', Matrix.one_mulVec]
  rw [sub_sub, key, hhdef]
  abel

end UnstructuredDemand.P2K

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace UnstructuredDemand.P2K

open UnstructuredDemand.P7

section generic
variable {dz dγ dm τ : ℕ}

def Kset (R ρ : ℝ) : Set (ZT dz dγ dm τ) :=
  {z | ‖z‖ ≤ R ∧ ρ ≤ |(toM z.1).det * ∏ t, (toM (z.2.2.2.2.2 t)).det| ∧
    ρ ≤ |(toM (Hz z)).det|}

lemma dets_of_prod {z : ZT dz dγ dm τ}
    (hne : (toM z.1).det * ∏ t, (toM (z.2.2.2.2.2 t)).det ≠ 0) :
    (toM z.1).det ≠ 0 ∧ ∀ t, (toM (z.2.2.2.2.2 t)).det ≠ 0 :=
  ⟨left_ne_zero_of_mul hne, fun t =>
    Finset.prod_ne_zero_iff.1 (right_ne_zero_of_mul hne) t (Finset.mem_univ t)⟩

lemma Kset_ca {R ρ : ℝ} (hρ : 0 < ρ) {z : ZT dz dγ dm τ} (hz : z ∈ Kset R ρ) :
    ContinuousAt Ψ z := by
  obtain ⟨-, h1, h2⟩ := hz
  have hne : (toM z.1).det * ∏ t, (toM (z.2.2.2.2.2 t)).det ≠ 0 := by
    intro h; rw [h, abs_zero] at h1; linarith
  have hH : (toM (Hz z)).det ≠ 0 := by
    intro h; rw [h, abs_zero] at h2; linarith
  exact Ψ_ca z (dets_of_prod hne).1 (dets_of_prod hne).2 hH

lemma Kset_compact (R ρ : ℝ) (hρ : 0 < ρ) : IsCompact (Kset R ρ : Set (ZT dz dγ dm τ)) := by
  set S1 : Set (ZT dz dγ dm τ) := {z | ‖z‖ ≤ R} ∩
    {z | ρ ≤ |(toM z.1).det * ∏ t, (toM (z.2.2.2.2.2 t)).det|} with hS1def
  have hg : Continuous (fun z : ZT dz dγ dm τ =>
      |(toM z.1).det * ∏ t, (toM (z.2.2.2.2.2 t)).det|) := by fun_prop
  have hS1 : IsClosed S1 :=
    (isClosed_le continuous_norm continuous_const).inter (isClosed_le continuous_const hg)
  have hdet : Continuous (fun A : P2 dγ dγ => |(toM A).det|) := by fun_prop
  have hf : ContinuousOn (fun z : ZT dz dγ dm τ => |(toM (Hz z)).det|) S1 := by
    intro z hz
    have hne : (toM z.1).det * ∏ t, (toM (z.2.2.2.2.2 t)).det ≠ 0 := by
      intro h; have := hz.2; simp only [Set.mem_setOf_eq, h, abs_zero] at this; linarith
    exact (hdet.continuousAt.comp (Hz_ca z (dets_of_prod hne).1 (dets_of_prod hne).2)).continuousWithinAt
  have hcl : IsClosed (Kset R ρ : Set (ZT dz dγ dm τ)) := by
    have := hf.preimage_isClosed_of_isClosed hS1 (isClosed_Ici (a := ρ))
    convert this using 1
    ext z
    simp only [Kset, hS1def, Set.mem_setOf_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ici,
      and_assoc]
  refine Metric.isCompact_of_isClosed_isBounded hcl
    ((Metric.isBounded_closedBall (x := (0 : ZT dz dγ dm τ)) (r := R)).subset fun z hz => ?_)
  rw [mem_closedBall_zero_iff]; exact hz.1

lemma dist_P2_lt {p q : ℕ} {A B : P2 p q} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ i j, |A i j - B i j| < δ) : dist A B < δ := by
  rw [dist_pi_lt_iff hδ]; intro i; rw [dist_pi_lt_iff hδ]; intro j
  rw [Real.dist_eq]; exact h i j

lemma dist_vec_lt {p : ℕ} {A B : Vec p} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ i, |A i - B i| < δ) : dist A B < δ := by
  rw [dist_pi_lt_iff hδ]; intro i; rw [Real.dist_eq]; exact h i

lemma out_c_le (x y : OutT dz dm τ) (a : Fin dz) : |x.1 a - y.1 a| ≤ dist x y := by
  rw [← Real.dist_eq]
  exact (dist_le_pi_dist x.1 y.1 a).trans (le_max_left _ _)

lemma out_d_le (x y : OutT dz dm τ) (t : Fin τ) (j : Fin dm) :
    |x.2.1 t j - y.2.1 t j| ≤ dist x y := by
  rw [← Real.dist_eq]
  refine (dist_le_pi_dist (x.2.1 t) (y.2.1 t) j).trans ?_
  refine (dist_le_pi_dist x.2.1 y.2.1 t).trans ?_
  exact (le_max_left _ _).trans (le_max_right _ _)

lemma out_det_le (x y : OutT dz dm τ) : |x.2.2 - y.2.2| ≤ dist x y := by
  rw [← Real.dist_eq]
  exact (le_max_right _ _).trans (le_max_right _ _)

end generic

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

lemma exists_large [IsFiniteMeasure μ] {f : Ω → ℝ} (hf : AEMeasurable f μ) {η : ℝ} (hη : 0 < η) :
    ∃ R : ℝ, 0 < R ∧ μ {w | R ≤ |f w|} ≤ ENNReal.ofReal η := by
  obtain ⟨K, hK, hev⟩ := BP.single (μ := μ) hf η hη
  obtain ⟨_, h⟩ := hev.exists
  exact ⟨K, hK, h⟩

lemma exists_small [IsFiniteMeasure μ] {g : Ω → ℝ} (hg : AEMeasurable g μ) (h0 : ∀ᵐ w ∂μ, g w ≠ 0)
    {η : ℝ} (hη : 0 < η) : ∃ ρ : ℝ, 0 < ρ ∧ μ {w | |g w| < ρ} ≤ ENNReal.ofReal η := by
  obtain ⟨K, hK, hle⟩ := exists_large hg.inv hη
  refine ⟨K⁻¹, inv_pos.2 hK, ?_⟩
  have hsub : {w | |g w| < K⁻¹} ⊆ {w | ¬ g w ≠ 0} ∪ {w | K ≤ |g⁻¹ w|} := by
    intro w hw
    simp only [Set.mem_setOf_eq] at hw
    by_cases hgw : g w = 0
    · exact Or.inl (by simp [hgw])
    · refine Or.inr ?_
      simp only [Set.mem_setOf_eq, Pi.inv_apply, abs_inv]
      have hpos : 0 < |g w| := abs_pos.2 hgw
      rw [le_inv_comm₀ hK hpos]; exact hw.le
  calc μ {w | |g w| < K⁻¹} ≤ μ {w | ¬ g w ≠ 0} + μ {w | K ≤ |g⁻¹ w|} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ 0 + ENNReal.ofReal η := add_le_add (le_of_eq (ae_iff.1 h0)) hle
    _ = _ := zero_add _

end UnstructuredDemand.P2K

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace UnstructuredDemand.P2K

open UnstructuredDemand.P7 UnstructuredDemand.P2

lemma meas_tuple {Ω' : Type*} [m : MeasurableSpace Ω'] {dz dγ dm τ : ℕ} (A : P2 dz dz) (B : P2 dz dγ)
    (C : Vec dz) (D : Vec dγ) (M : Ω' → Fin τ → P2 dm dγ) (W : Ω' → Fin τ → P2 dm dm)
    (hM : ∀ t a l, Measurable (fun w => M w t a l)) (hW : ∀ t j k, Measurable (fun w => W w t j k)) :
    Measurable (fun w => ((A, B, C, D, M w, W w) : ZT dz dγ dm τ)) := by
  refine measurable_const.prodMk (measurable_const.prodMk (measurable_const.prodMk
    (measurable_const.prodMk (Measurable.prodMk ?_ ?_))))
  · exact measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun a =>
      measurable_pi_lambda _ fun l => hM t a l
  · exact measurable_pi_lambda _ fun t => measurable_pi_lambda _ fun j =>
      measurable_pi_lambda _ fun k => hW t j k

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
variable {E : Case1Experiment Ω dγ dz dm dMarket τ} {μ : Measure Ω} [IsProbabilityMeasure μ]

noncomputable def Yn (E : Case1Experiment Ω dγ dz dm dMarket τ) (n : ℕ) (w : Ω) : ZT dz dγ dm τ :=
  (case1VHat E n w, case1GHat E n w, case1KHat E n w, case1KGradHat E n w,
    fun t => case1MHat E n t w, fun t => case1VHatMicro E n t w)

lemma Ψ_Yn (n : ℕ) (w : Ω) : Ψ (Yn E n w) =
    (case1cHat E n w, fun t => case1dHat E n t w, (case1HHat E n w).det) := rfl

lemma Hz_Yn (n : ℕ) (w : Ω) : toM (Hz (Yn E n w)) = case1HHat E n w := rfl

lemma V_unit (hA1 : Case1Assumption1 E μ) : IsUnit (case1V E μ).det := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hV, -⟩ := hA1
  exact isUnit_of_quad_pos _ hV.2

lemma ae_pos (hA1 : Case1Assumption1 E μ) : ∀ᵐ w ∂μ,
    (∀ t, IsUnit ((E.r t • E.microCov t w : Mat dm dm)).det) ∧ IsUnit (case1H E μ w).det := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ε, hε, hae, hr⟩ := hA1
  filter_upwards [hae] with w hw
  refine ⟨fun t => isUnit_of_quad_pos _ fun x hx => ?_,
    isUnit_of_quad_pos _ (quad_pos_of_minEigenvalue _ ε hε hw.2)⟩
  rw [quadForm_smul_mat]
  exact mul_pos (hr t).1 (quad_pos_of_minEigenvalue _ ε hε (hw.1 t) x hx)

namespace AggPack

noncomputable def Yl (P : AggPack E μ) (w : Ω) : ZT dz dγ dm τ :=
  (case1V E μ, case1G E μ, case1K E μ, case1KGradientMean E μ,
    fun t => P.Mt t w, fun t => E.r t • E.microCov t w)

noncomputable def cW (P : AggPack E μ) (w : Ω) : Vec dz := (Ψ (P.Yl w)).1
noncomputable def dW (P : AggPack E μ) (w : Ω) : Fin τ → Vec dm := (Ψ (P.Yl w)).2.1

lemma Hz_Yl (P : AggPack E μ) {w : Ω} (hw : ∀ t, P.Mt t w = case1M E t w) :
    toM (Hz (P.Yl w)) = case1H E μ w := by
  have h1 : toM (Hz (P.Yl w)) = (case1G E μ).transpose * (case1V E μ)⁻¹ * case1G E μ +
      ∑ t, (P.Mt t w).transpose * ((E.r t) • E.microCov t w)⁻¹ * P.Mt t w := rfl
  rw [h1]
  simp only [hw]
  rfl

lemma Yl_meas (P : AggPack E μ) (hA1 : Case1Assumption1 E μ) : Measurable[E.conditioning] P.Yl := by
  have hcov : ∀ (t : Fin τ) (j k : Fin dm), Measurable[E.conditioning] (fun w ↦ E.microCov t w j k) := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hcov, -⟩ := hA1
    exact hcov
  exact meas_tuple (m := E.conditioning) _ _ _ _ (fun w t => P.Mt t w)
    (fun w t => (E.r t • E.microCov t w : Mat dm dm)) (fun t a l => P.Mt_meas hA1 t a l)
    (fun t j k => (hcov t j k).const_mul (E.r t))

lemma Yl_meas' (P : AggPack E μ) (hA1 : Case1Assumption1 E μ) : Measurable P.Yl :=
  (P.Yl_meas hA1).mono (conditioning_le E μ hA1) le_rfl

lemma ae_good (P : AggPack E μ) (hA1 : Case1Assumption1 E μ) : ∀ᵐ w ∂μ,
    (∀ t, P.Mt t w = case1M E t w) ∧ (∀ t, IsUnit ((E.r t • E.microCov t w : Mat dm dm)).det) ∧
      IsUnit (toM (Hz (P.Yl w))).det := by
  filter_upwards [P.Mt_ae, ae_pos hA1] with w h1 h2
  exact ⟨h1, h2.1, by rw [P.Hz_Yl h1]; exact h2.2⟩

theorem orth (P : AggPack E μ) (hA1 : Case1Assumption1 E μ) :
    Case1OrthogonalWeights E μ P.cW P.dW := by
  refine ⟨measurable_fst.comp (measurable_Ψ.comp (P.Yl_meas hA1)), fun t =>
    (measurable_pi_apply t).comp (measurable_fst.comp (measurable_snd.comp
      (measurable_Ψ.comp (P.Yl_meas hA1)))), ?_⟩
  filter_upwards [P.ae_good hA1] with w hw
  have h := orth_alg (P.Yl w) hw.2.2
  have e : ∀ t, toM ((P.Yl w).2.2.2.2.1 t) = case1M E t w := hw.1
  simp only [e] at h
  exact h

section hat
variable (P : AggPack E μ) (hA1 : Case1Assumption1 E μ)
  (hγ : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖E.γHat n w - E.γ0‖ < δ))
  (hmc : ∀ t j k, TP μ (fun n w => case1VHatMicro E n t w j k - E.r t * E.microCov t w j k))
include P hA1 hγ hmc

lemma Yn_close : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => dist (Yn E n w) (P.Yl w) < δ) := by
  intro δ hδ
  have hV := wp1_forall (fun p : Fin dz × Fin dz => fun n w =>
    |case1VHat E n w p.1 p.2 - case1V E μ p.1 p.2| < δ)
    (fun p => TP_iff_wp1.1 (P.tp_VHat hγ p.1 p.2) δ hδ)
  have hG := wp1_forall (fun p : Fin dz × Fin dγ => fun n w =>
    |case1GHat E n w p.1 p.2 - case1G E μ p.1 p.2| < δ)
    (fun p => TP_iff_wp1.1 (P.tp_GHat hγ p.1 p.2) δ hδ)
  have hK := wp1_forall (fun a : Fin dz => fun n w => |case1KHat E n w a - case1K E μ a| < δ)
    (fun a => TP_iff_wp1.1 (P.tp_KHat hγ a) δ hδ)
  have hk := wp1_forall (fun a : Fin dγ => fun n w =>
    |case1KGradHat E n w a - case1KGradientMean E μ a| < δ)
    (fun a => TP_iff_wp1.1 (P.tp_KGradHat hγ a) δ hδ)
  have hM := wp1_forall (fun p : Fin τ × Fin dm × Fin dγ => fun n w =>
    |case1MHat E n p.1 w p.2.1 p.2.2 - P.Mt p.1 w p.2.1 p.2.2| < δ)
    (fun p => TP_iff_wp1.1 (P.tp_MHat hγ p.1 p.2.1 p.2.2) δ hδ)
  have hW := wp1_forall (fun p : Fin τ × Fin dm × Fin dm => fun n w =>
    |case1VHatMicro E n p.1 w p.2.1 p.2.2 - E.r p.1 * E.microCov p.1 w p.2.1 p.2.2| < δ)
    (fun p => TP_iff_wp1.1 (hmc p.1 p.2.1 p.2.2) δ hδ)
  refine wp1_mono (fun n w h => ?_) (wp1_and hV (wp1_and hG (wp1_and hK (wp1_and hk
    (wp1_and hM hW)))))
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp only [Prod.dist_eq, max_lt_iff]
  refine ⟨dist_P2_lt hδ fun i j => h1 (i, j), dist_P2_lt hδ fun i j => h2 (i, j),
    dist_vec_lt hδ fun i => h3 i, dist_vec_lt hδ fun i => h4 i, ?_, ?_⟩
  · rw [dist_pi_lt_iff hδ]; exact fun t => dist_P2_lt hδ fun i j => h5 (t, i, j)
  · rw [dist_pi_lt_iff hδ]; exact fun t => dist_P2_lt hδ fun i j => h6 (t, i, j)

lemma Ψ_close : ∀ ε : ℝ, 0 < ε →
    WithProbabilityOne μ (fun n w => dist (Ψ (Yn E n w)) (Ψ (P.Yl w)) < ε) := by
  refine cmt Ψ (Yn E) P.Yl (P.Yn_close hA1 hγ hmc) fun η hη => ?_
  have hYm := P.Yl_meas' hA1
  have hη3 : 0 < η / 3 := by positivity
  obtain ⟨R, hR, hRm⟩ := exists_large (μ := μ)
    ((continuous_norm.measurable.comp hYm).aemeasurable) hη3
  have hg1m : Measurable (fun w => (toM (P.Yl w).1).det * ∏ t, (toM ((P.Yl w).2.2.2.2.2 t)).det) := by
    have : Continuous (fun z : ZT dz dγ dm τ =>
        (toM z.1).det * ∏ t, (toM (z.2.2.2.2.2 t)).det) := by fun_prop
    exact this.measurable.comp hYm
  have hg2m : Measurable (fun w => (toM (Hz (P.Yl w))).det) := by
    have : Continuous (fun A : P2 dγ dγ => (toM A).det) := by fun_prop
    exact this.measurable.comp (measurable_Hz.comp hYm)
  have hVu := V_unit hA1
  obtain ⟨ρ1, hρ1, hρ1m⟩ := exists_small hg1m.aemeasurable
    ((P.ae_good hA1).mono fun w hw => mul_ne_zero hVu.ne_zero
      (Finset.prod_ne_zero_iff.2 fun t _ => (hw.2.1 t).ne_zero)) hη3
  obtain ⟨ρ2, hρ2, hρ2m⟩ := exists_small hg2m.aemeasurable
    ((P.ae_good hA1).mono fun w hw => hw.2.2.ne_zero) hη3
  refine ⟨Kset R (min ρ1 ρ2), Kset_compact R _ (lt_min hρ1 hρ2),
    fun z hz => Kset_ca (lt_min hρ1 hρ2) hz, ?_⟩
  have hsub : {w | P.Yl w ∉ Kset R (min ρ1 ρ2)} ⊆ ({w | R ≤ |‖P.Yl w‖|} ∪
      {w | |(toM (P.Yl w).1).det * ∏ t, (toM ((P.Yl w).2.2.2.2.2 t)).det| < ρ1}) ∪
      {w | |(toM (Hz (P.Yl w))).det| < ρ2} := by
    intro w hw
    simp only [Kset, Set.mem_setOf_eq, not_and_or, not_le] at hw
    simp only [Set.mem_union, Set.mem_setOf_eq, abs_norm]
    rcases hw with h | h | h
    · exact Or.inl (Or.inl h.le)
    · exact Or.inl (Or.inr (lt_of_lt_of_le h (min_le_left _ _)))
    · exact Or.inr (lt_of_lt_of_le h (min_le_right _ _))
  calc μ {w | P.Yl w ∉ Kset R (min ρ1 ρ2)}
      ≤ μ {w | R ≤ |‖P.Yl w‖|} + μ {w | |(toM (P.Yl w).1).det *
          ∏ t, (toM ((P.Yl w).2.2.2.2.2 t)).det| < ρ1} +
        μ {w | |(toM (Hz (P.Yl w))).det| < ρ2} :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add_left (measure_union_le _ _) _))
    _ ≤ ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) :=
        add_le_add (add_le_add hRm hρ1m) hρ2m
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

theorem tp_c (a : Fin dz) : TP μ (fun n w => case1cHat E n w a - P.cW w a) := by
  refine TP_iff_wp1.2 fun ε hε => wp1_mono (fun n w h => ?_) (P.Ψ_close hA1 hγ hmc ε hε)
  rw [Ψ_Yn] at h
  exact lt_of_le_of_lt (out_c_le (case1cHat E n w, fun t => case1dHat E n t w,
    (case1HHat E n w).det) (Ψ (P.Yl w)) a) h

theorem tp_d (t : Fin τ) (j : Fin dm) : TP μ (fun n w => case1dHat E n t w j - P.dW w t j) := by
  refine TP_iff_wp1.2 fun ε hε => wp1_mono (fun n w h => ?_) (P.Ψ_close hA1 hγ hmc ε hε)
  rw [Ψ_Yn] at h
  exact lt_of_le_of_lt (out_d_le (case1cHat E n w, fun t => case1dHat E n t w,
    (case1HHat E n w).det) (Ψ (P.Yl w)) t j) h

theorem wp1_HHat_unit : WithProbabilityOne μ (fun n w => IsUnit (case1HHat E n w).det) := by
  have hYm := P.Yl_meas' hA1
  have hg2m : Measurable (fun w => (toM (Hz (P.Yl w))).det) := by
    have : Continuous (fun A : P2 dγ dγ => (toM A).det) := by fun_prop
    exact this.measurable.comp (measurable_Hz.comp hYm)
  refine tendsto_zero_of_ofReal fun η hη => ?_
  obtain ⟨ρ, hρ, hρm⟩ := exists_small hg2m.aemeasurable
    ((P.ae_good hA1).mono fun w hw => hw.2.2.ne_zero) (half_pos hη)
  filter_upwards [ev_le_of_tendsto (P.Ψ_close hA1 hγ hmc ρ hρ) (half_pos hη)] with n hn
  have hsub : {w | ¬ IsUnit (case1HHat E n w).det} ⊆
      {w | |(toM (Hz (P.Yl w))).det| < ρ} ∪
        {w | ¬ dist (Ψ (Yn E n w)) (Ψ (P.Yl w)) < ρ} := by
    intro w hw
    simp only [Set.mem_setOf_eq, isUnit_iff_ne_zero, not_not] at hw
    simp only [Set.mem_union, Set.mem_setOf_eq]
    by_contra hc
    push Not at hc
    have h1 := lt_of_le_of_lt (out_det_le (Ψ (Yn E n w)) (Ψ (P.Yl w))) (lt_of_lt_of_le hc.2 le_rfl)
    rw [Ψ_Yn] at h1
    simp only [hw, zero_sub, abs_neg] at h1
    have : (Ψ (P.Yl w)).2.2 = (toM (Hz (P.Yl w))).det := rfl
    rw [this] at h1
    linarith [hc.1]
  calc μ {w | ¬ IsUnit (case1HHat E n w).det}
      ≤ μ {w | |(toM (Hz (P.Yl w))).det| < ρ} +
        μ {w | ¬ dist (Ψ (Yn E n w)) (Ψ (P.Yl w)) < ρ} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hρm hn
    _ = ENNReal.ofReal η := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

end hat

end AggPack

end UnstructuredDemand.P2K

open Filter Topology Set MeasureTheory Finset

namespace UnstructuredDemand.P7

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

def ConvP (μ : Measure Ω) {X : Type*} [TopologicalSpace X] (Y : ℕ → Ω → X) (x0 : X) : Prop :=
  ∀ U ∈ 𝓝 x0, WithProbabilityOne μ (fun n w => Y n w ∈ U)

lemma ConvP.eventually {X : Type*} [TopologicalSpace X] {Y : ℕ → Ω → X} {x0 : X}
    (h : ConvP μ Y x0) {P : X → Prop} (hP : ∀ᶠ x in 𝓝 x0, P x) :
    WithProbabilityOne μ (fun n w => P (Y n w)) := h _ hP

lemma ConvP.comp {X Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y']
    {Y : ℕ → Ω → X} {x0 : X} (h : ConvP μ Y x0) (f : X → Y') (hf : ContinuousAt f x0) :
    ConvP μ (fun n w => f (Y n w)) (f x0) := fun U hU => h _ (hf.preimage_mem_nhds hU)

lemma ConvP.compWithin {X Y' : Type*} [TopologicalSpace X] [TopologicalSpace Y']
    {Y : ℕ → Ω → X} {x0 : X} (h : ConvP μ Y x0) (s : Set X) (hs : ∀ n w, Y n w ∈ s)
    (f : X → Y') (hf : ContinuousWithinAt f s x0) :
    ConvP μ (fun n w => f (Y n w)) (f x0) := by
  intro U hU
  obtain ⟨V, hV, hVU⟩ := mem_nhdsWithin.1 (hf hU) |> fun ⟨V, hVo, hx0, hsub⟩ =>
    (⟨V, hVo.mem_nhds hx0, hsub⟩ : ∃ V ∈ 𝓝 x0, V ∩ s ⊆ f ⁻¹' U)
  exact wp1_mono (fun n w hw => hVU ⟨hw, hs n w⟩) (h V hV)

lemma ConvP.eventuallyWithin {X : Type*} [TopologicalSpace X] {Y : ℕ → Ω → X} {x0 : X}
    (h : ConvP μ Y x0) (s : Set X) (hs : ∀ n w, Y n w ∈ s) {P : X → Prop}
    (hP : ∀ᶠ x in 𝓝[s] x0, P x) : WithProbabilityOne μ (fun n w => P (Y n w)) := by
  obtain ⟨V, hVo, hx0, hsub⟩ := mem_nhdsWithin.1 hP
  exact wp1_mono (fun n w hw => hsub ⟨hw, hs n w⟩) (h V (hVo.mem_nhds hx0))

lemma ConvP.prod {X X' : Type*} [TopologicalSpace X] [TopologicalSpace X']
    {Y : ℕ → Ω → X} {x0 : X} {Y' : ℕ → Ω → X'} {x0' : X'}
    (h : ConvP μ Y x0) (h' : ConvP μ Y' x0') :
    ConvP μ (fun n w => (Y n w, Y' n w)) (x0, x0') := by
  intro U hU
  obtain ⟨V, hV, W, hW, hVW⟩ := mem_nhds_prod_iff.1 hU
  exact wp1_mono (fun n w hw => hVW ⟨hw.1, hw.2⟩) (wp1_and (h V hV) (h' W hW))

lemma convP_of_norm {E : Type*} [SeminormedAddCommGroup E] {Y : ℕ → Ω → E} {x0 : E}
    (h : ∀ ε > 0, WithProbabilityOne μ (fun n w => ‖Y n w - x0‖ < ε)) : ConvP μ Y x0 := by
  intro U hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU
  exact wp1_mono (fun n w hw => hball (by rw [Metric.mem_ball, dist_eq_norm]; exact hw)) (h ε hε)

lemma ConvP.norm_lt {E : Type*} [SeminormedAddCommGroup E] {Y : ℕ → Ω → E} {x0 : E}
    (h : ConvP μ Y x0) (ε : ℝ) (hε : 0 < ε) :
    WithProbabilityOne μ (fun n w => ‖Y n w - x0‖ < ε) := by
  refine wp1_mono (fun n w hw => ?_) (h _ (Metric.ball_mem_nhds x0 hε))
  rwa [Metric.mem_ball, dist_eq_norm] at hw

lemma convP_mat {m k : ℕ} {Y : ℕ → Ω → Mat m k} {x0 : Mat m k}
    (h : ∀ a b, ∀ ε > 0, WithProbabilityOne μ (fun n w => |Y n w a b - x0 a b| < ε)) :
    ConvP μ Y x0 := by
  intro U hU
  have hU' : U ∈ @nhds (Fin m → Fin k → ℝ) _ x0 := hU
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 hU'
  have hall := wp1_forall (μ := μ) (fun ab : Fin m × Fin k => fun n w =>
    |Y n w ab.1 ab.2 - x0 ab.1 ab.2| < ε / 2) (fun ab => h ab.1 ab.2 _ (by positivity))
  refine wp1_mono (fun n w hw => hball ?_) hall
  show @dist (Fin m → Fin k → ℝ) _ (Y n w) x0 < ε
  refine (dist_pi_lt_iff hε).2 fun a => (dist_pi_lt_iff hε).2 fun b => ?_
  rw [Real.dist_eq]
  exact lt_of_lt_of_le (hw (a, b)) (by linarith)

lemma ConvP.entries {m k : ℕ} {Y : ℕ → Ω → Mat m k} {x0 : Mat m k} (h : ConvP μ Y x0)
    (ε : ℝ) (hε : 0 < ε) :
    WithProbabilityOne μ (fun n w => ∀ a b, |Y n w a b - x0 a b| < ε) := by
  refine h.eventually (P := fun x : Mat m k => ∀ a b, |x a b - x0 a b| < ε) ?_
  have : ∀ a b, ∀ᶠ x in 𝓝 x0, |(x : Mat m k) a b - x0 a b| < ε := fun a b => by
    have hc : ContinuousAt (fun x : Mat m k => x a b) x0 :=
      ((continuous_apply b).comp (continuous_apply a)).continuousAt
    have := hc.preimage_mem_nhds (Metric.ball_mem_nhds (x0 a b) hε)
    filter_upwards [this] with x hx
    rwa [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hx
  filter_upwards [eventually_all.2 fun a => eventually_all.2 (this a)] with x hx
  exact hx

lemma mulVec_norm_le {m k : ℕ} (B : Mat m k) (c : ℝ) (hc : 0 ≤ c) (hB : ∀ a b, |B a b| ≤ c)
    (x : Vec k) : ‖B.mulVec x‖ ≤ (k * c) * ‖x‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun a => ?_
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  calc ∑ b, |B a b * x b| ≤ ∑ _b : Fin k, c * ‖x‖ := by
        refine Finset.sum_le_sum fun b _ => ?_
        rw [abs_mul]
        exact mul_le_mul (hB a b) (by simpa [Real.norm_eq_abs] using norm_le_pi_norm x b)
          (abs_nonneg _) hc
    _ = k * c * ‖x‖ := by simp; ring

lemma exists_entry_bound {m k : ℕ} (B : Mat m k) : ∃ c ≥ 0, ∀ a b, |B a b| ≤ c :=
  ⟨∑ a, ∑ b, |B a b|, by positivity, fun a b =>
    le_trans (Finset.single_le_sum (f := fun b => |B a b|) (fun b _ => abs_nonneg _)
      (Finset.mem_univ b))
      (Finset.single_le_sum (f := fun a => ∑ b, |B a b|)
        (fun a _ => Finset.sum_nonneg fun b _ => abs_nonneg _) (Finset.mem_univ a))⟩

lemma entry_bound_of_close {m k : ℕ} (B B0 : Mat m k) (c η : ℝ) (hB0 : ∀ a b, |B0 a b| ≤ c)
    (h : ∀ a b, |B a b - B0 a b| < η) : ∀ a b, |B a b| ≤ c + η := fun a b => by
  have h1 := hB0 a b; have h2 := h a b
  calc |B a b| = |(B a b - B0 a b) + B0 a b| := by ring_nf
    _ ≤ |B a b - B0 a b| + |B0 a b| := abs_add_le _ _
    _ ≤ c + η := by linarith

lemma minSingularValue_spec {m k : ℕ} (A : Mat m k) (x : Vec k) :
    minSingularValue A * ‖x‖ ≤ ‖A.mulVec x‖ := by
  by_cases hx : x = 0
  · simp [hx]
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hbdd : BddBelow {r : ℝ | ∃ x : Vec k, ‖x‖ = 1 ∧ r = ‖Matrix.mulVec A x‖} :=
    ⟨0, fun r ⟨_, _, hr⟩ => hr ▸ norm_nonneg _⟩
  have hmem : ‖A.mulVec (‖x‖⁻¹ • x)‖ ∈ {r : ℝ | ∃ x : Vec k, ‖x‖ = 1 ∧ r = ‖Matrix.mulVec A x‖} :=
    ⟨‖x‖⁻¹ • x, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne'], rfl⟩
  have := csInf_le hbdd hmem
  rw [Matrix.mulVec_smul, norm_smul, norm_inv, norm_norm] at this
  unfold minSingularValue
  calc sInf {r : ℝ | ∃ x : Vec k, ‖x‖ = 1 ∧ r = ‖Matrix.mulVec A x‖} * ‖x‖
      ≤ ‖x‖⁻¹ * ‖A.mulVec x‖ * ‖x‖ := mul_le_mul_of_nonneg_right this hxn.le
    _ = ‖A.mulVec x‖ := by field_simp

lemma minSingularValue_pos {m k : ℕ} (A : Mat m k) (hk : 0 < k) (hA : FullColumnRank A) :
    0 < minSingularValue A := by
  have hcomp : IsCompact (Metric.sphere (0 : Vec k) 1) := isCompact_sphere 0 1
  have hne : (Metric.sphere (0 : Vec k) 1).Nonempty :=
    ⟨Pi.single ⟨0, hk⟩ 1, by rw [mem_sphere_zero_iff_norm, Pi.norm_single, norm_one]⟩
  have hcont : Continuous (fun x : Vec k => ‖A.mulVec x‖) :=
    (continuous_const.matrix_mulVec continuous_id).norm
  obtain ⟨x0, hx0, hmin⟩ := hcomp.exists_isMinOn hne hcont.continuousOn
  rw [mem_sphere_zero_iff_norm] at hx0
  have hx0ne : x0 ≠ 0 := fun h => by rw [h, norm_zero] at hx0; exact zero_ne_one hx0
  have hpos : 0 < ‖A.mulVec x0‖ := by
    refine norm_pos_iff.2 fun h => hx0ne (hA ?_)
    rw [h, Matrix.mulVec_zero]
  refine lt_of_lt_of_le hpos ?_
  unfold minSingularValue
  refine le_csInf ⟨_, x0, hx0, rfl⟩ fun r ⟨x, hx, hr⟩ => ?_
  rw [hr]
  exact hmin (by rw [mem_sphere_zero_iff_norm]; exact hx)

end UnstructuredDemand.P7

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace UnstructuredDemand.G4

open UnstructuredDemand.P7 UnstructuredDemand.P2 UnstructuredDemand.P2K

noncomputable def symmz {d : ℕ} (A : Mat d d) : Mat d d := (1 / 2 : ℝ) • (A + A.transpose)

lemma symmz_of {d : ℕ} (A : Mat d d) (h : A.transpose = A) : symmz A = A := by
  unfold symmz; rw [h]; ext i j; simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]; ring

lemma symmz_isSymm {d : ℕ} (A : Mat d d) : (symmz A).IsSymm := by
  unfold symmz Matrix.IsSymm
  rw [Matrix.transpose_smul, Matrix.transpose_add, Matrix.transpose_transpose, add_comm]

lemma continuous_symmz {d : ℕ} : Continuous (symmz : Mat d d → Mat d d) := by
  unfold symmz
  exact ((continuous_id (X := Mat d d)).add (continuous_id (X := Mat d d)).matrix_transpose).const_smul (1 / 2 : ℝ)

def Good {d : ℕ} (ε0 : ℝ) : Set (Mat d d) :=
  {A | A.transpose = A ∧ ∀ x : Vec d, ε0 * ‖x‖ ^ 2 ≤ quadForm A x}

lemma continuous_quadForm {d : ℕ} (x : Vec d) : Continuous (fun A : Mat d d => quadForm A x) := by
  unfold quadForm
  exact continuous_const.dotProduct (continuous_id.matrix_mulVec continuous_const)

lemma isClosed_Good {d : ℕ} (ε0 : ℝ) : IsClosed (Good (d := d) ε0) := by
  have h1 : IsClosed {A : Mat d d | A.transpose = A} :=
    isClosed_eq continuous_id.matrix_transpose continuous_id
  have h2 : IsClosed {A : Mat d d | ∀ x : Vec d, ε0 * ‖x‖ ^ 2 ≤ quadForm A x} := by
    have : {A : Mat d d | ∀ x : Vec d, ε0 * ‖x‖ ^ 2 ≤ quadForm A x} =
        ⋂ x : Vec d, {A | ε0 * ‖x‖ ^ 2 ≤ quadForm A x} := by ext A; simp
    rw [this]
    exact isClosed_iInter fun x => isClosed_le continuous_const (continuous_quadForm x)
  exact h1.inter h2

lemma pd_of_Good {d : ℕ} {ε0 : ℝ} (hε0 : 0 < ε0) {A : Mat d d} (hA : A ∈ Good ε0) :
    IsPositiveDefinite A := by
  refine ⟨?_, fun x hx => ?_⟩
  · unfold Matrix.IsHermitian; rw [Matrix.conjTranspose_eq_transpose_of_trivial]; exact hA.1
  · have := hA.2 x
    have : 0 < ε0 * ‖x‖ ^ 2 := by have := norm_pos_iff.2 hx; positivity
    linarith [hA.2 x]

lemma quad_ge_of_minEigenvalue {k : ℕ} (A : Mat k k) (ε : ℝ) (hε : 0 < ε)
    (h : ε ≤ minEigenvalue A) (x : Vec k) : ε * ‖x‖ ^ 2 ≤ quadForm A x := by
  by_cases hx : x = 0
  · simp [hx, quadForm]
  have hbdd : BddBelow {r : ℝ | ∃ x : Vec k, ‖x‖ = 1 ∧ r = quadForm A x} := by
    by_contra hb
    have := Real.sInf_of_not_bddBelow hb
    unfold minEigenvalue at h
    rw [this] at h; linarith
  have hxn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hmem : quadForm A (‖x‖⁻¹ • x) ∈ {r : ℝ | ∃ x : Vec k, ‖x‖ = 1 ∧ r = quadForm A x} :=
    ⟨‖x‖⁻¹ • x, by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn.ne'], rfl⟩
  have h1 := csInf_le hbdd hmem
  unfold minEigenvalue at h
  rw [quadForm_smul_vec] at h1
  have h2 : ε ≤ (‖x‖⁻¹) ^ 2 * quadForm A x := h.trans h1
  have h3 : (‖x‖⁻¹) ^ 2 * quadForm A x * ‖x‖ ^ 2 = quadForm A x := by field_simp
  nlinarith [sq_nonneg ‖x‖]

lemma ca_mul {X : Type*} [TopologicalSpace X] {l m n : ℕ} {f : X → Mat l m} {g : X → Mat m n}
    {x : X} (hf : ContinuousAt f x) (hg : ContinuousAt g x) :
    ContinuousAt (fun y => f y * g y) x :=
  ((continuous_fst.matrix_mul continuous_snd).continuousAt).comp
    (f := fun y => (f y, g y)) (hf.prodMk hg)

section maps
variable {dz dγ dm τ : ℕ}

noncomputable def Rz (z : ZT dz dγ dm τ) : P2 dγ dγ := matrixInvSqrt (symmz (toM (Hz z)))
noncomputable def Tz (z : ZT dz dγ dm τ) : P2 dγ dγ := toM (Rz z) * toM (Hz z)
noncomputable def Pz (z : ZT dz dγ dm τ) : P2 dγ dz :=
  toM (Rz z) * (toM z.2.1).transpose * toM (minv z.1)
noncomputable def Qz (z : ZT dz dγ dm τ) : Fin τ → P2 dγ dm := fun t =>
  toM (Rz z) * (toM (z.2.2.2.2.1 t)).transpose * toM (minv (z.2.2.2.2.2 t))

noncomputable def Φz (z : ZT dz dγ dm τ) :
    P2 dγ dγ × P2 dγ dγ × P2 dγ dz × (Fin τ → P2 dγ dm) :=
  (Hz z, Tz z, Pz z, Qz z)

def Kp (ε0 R ρ : ℝ) : Set (ZT dz dγ dm τ) :=
  Kset R ρ ∩ {z | toM (Hz z) ∈ Good ε0}

lemma Kp_dets {ε0 R ρ : ℝ} (hρ : 0 < ρ) {z : ZT dz dγ dm τ} (hz : z ∈ Kp ε0 R ρ) :
    (toM z.1).det ≠ 0 ∧ (∀ t, (toM (z.2.2.2.2.2 t)).det ≠ 0) := by
  obtain ⟨⟨-, h1, -⟩, -⟩ := hz
  have hne : (toM z.1).det * ∏ t, (toM (z.2.2.2.2.2 t)).det ≠ 0 := by
    intro h; rw [h, abs_zero] at h1; linarith
  exact dets_of_prod hne

lemma Rz_ca {ε0 : ℝ} (hε0 : 0 < ε0) (z : ZT dz dγ dm τ) (hc : ContinuousAt Hz z)
    (hG : toM (Hz z) ∈ Good ε0) : ContinuousAt Rz z := by
  have h1 := (matrixSqrt_continuity _ (pd_of_Good hε0 hG)).2.1
  have h3 : symmz (toM (Hz z)) = toM (Hz z) := symmz_of _ hG.1
  have h2 : ContinuousAt (fun z => symmz (toM (Hz z))) z :=
    continuous_symmz.continuousAt.comp (f := fun z => toM (Hz z)) hc
  rw [← h3] at h1
  have := h1.comp (f := fun z => symmz (toM (Hz z))) (s := Set.univ) h2.continuousWithinAt
    (fun z _ => symmz_isSymm _)
  exact (continuousWithinAt_univ _ _).1 this

lemma Φz_ca {ε0 R ρ : ℝ} (hε0 : 0 < ε0) (hρ : 0 < ρ) {z : ZT dz dγ dm τ} (hz : z ∈ Kp ε0 R ρ) :
    ContinuousAt Φz z := by
  obtain ⟨hV, hW⟩ := Kp_dets hρ hz
  have hH := Hz_ca z hV hW
  have hR := Rz_ca hε0 z hH hz.2
  have hVc : ContinuousAt (fun z : ZT dz dγ dm τ => minv z.1) z := by
    have h1 : ContinuousAt (fun y : ZT dz dγ dm τ => y.1) z := by fun_prop
    exact ContinuousAt.comp (g := minv) (minv_ca _ hV) h1
  have hWc : ∀ t, ContinuousAt (fun z : ZT dz dγ dm τ => minv (z.2.2.2.2.2 t)) z := fun t => by
    have h1 : ContinuousAt (fun y : ZT dz dγ dm τ => y.2.2.2.2.2 t) z := by fun_prop
    exact ContinuousAt.comp (g := minv) (minv_ca _ (hW t)) h1
  have hT : ContinuousAt Tz z := by
    have h := ca_mul (X := ZT dz dγ dm τ) (f := fun y => toM (Rz y)) (g := fun y => toM (Hz y)) hR hH
    exact h
  have hP : ContinuousAt Pz z := by
    have hG : ContinuousAt (fun y : ZT dz dγ dm τ => (toM y.2.1).transpose) z :=
      ((continuous_toM.comp (continuous_fst.comp continuous_snd)).matrix_transpose).continuousAt
    have h := ca_mul (X := ZT dz dγ dm τ) (f := fun y => toM (Rz y) * (toM y.2.1).transpose)
      (g := fun y => toM (minv y.1))
      (ca_mul (f := fun y => toM (Rz y)) (g := fun y => (toM y.2.1).transpose) hR hG) hVc
    exact h
  have hQ : ContinuousAt Qz z := by
    refine continuousAt_pi.2 fun t => ?_
    have hM : ContinuousAt (fun y : ZT dz dγ dm τ => (toM (y.2.2.2.2.1 t)).transpose) z :=
      ((continuous_toM.comp ((continuous_apply t).comp (continuous_fst.comp (continuous_snd.comp
        (continuous_snd.comp (continuous_snd.comp continuous_snd)))))).matrix_transpose).continuousAt
    have h := ca_mul (X := ZT dz dγ dm τ) (f := fun y => toM (Rz y) * (toM (y.2.2.2.2.1 t)).transpose)
      (g := fun y => toM (minv (y.2.2.2.2.2 t)))
      (ca_mul (f := fun y => toM (Rz y)) (g := fun y => (toM (y.2.2.2.2.1 t)).transpose) hR hM) (hWc t)
    exact h
  exact hH.prodMk (hT.prodMk (hP.prodMk hQ))

lemma isCompact_Kp {ε0 R ρ : ℝ} (hρ : 0 < ρ) : IsCompact (Kp ε0 R ρ : Set (ZT dz dγ dm τ)) := by
  have hK := Kset_compact (dz := dz) (dγ := dγ) (dm := dm) (τ := τ) R ρ hρ
  have hon : ContinuousOn (fun z : ZT dz dγ dm τ => toM (Hz z)) (Kset R ρ) := by
    intro z hz
    obtain ⟨-, h1, -⟩ := hz
    have hne : (toM z.1).det * ∏ t, (toM (z.2.2.2.2.2 t)).det ≠ 0 := by
      intro h; rw [h, abs_zero] at h1; linarith
    exact (Hz_ca z (dets_of_prod hne).1 (dets_of_prod hne).2).continuousWithinAt
  have hcl := hon.preimage_isClosed_of_isClosed hK.isClosed (isClosed_Good (d := dγ) ε0)
  exact hK.of_isClosed_subset hcl (by intro z hz; exact hz.1)

end maps

end UnstructuredDemand.G4

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace UnstructuredDemand.P2K
open UnstructuredDemand.P7

namespace IIDFam
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
variable {X : Type*} [MeasurableSpace X] {d q : ℕ}
variable {ξ : ℕ → Ω → X} {N : Set (Vec d)} {γ0 : Vec d} {f : Vec d → X → Vec q} {D : ℕ → Ω → ℝ}

theorem taylor_bd [IsProbabilityMeasure μ] (P : IIDFam μ ξ N γ0 f D) (a : Fin q)
    (γHat : ℕ → Ω → Vec d)
    (hγ : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖γHat n w - γ0‖ < δ))
    : ∃ L : ℝ, 0 ≤ L ∧ WithProbabilityOne μ (fun n w =>
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (γHat n w) (ξ i w) a -
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f γ0 (ξ i w) a -
        ∑ l, (γHat n w - γ0) l * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          fderiv ℝ (fun g => f g (ξ i w) a) (γHat n w) (Pi.single l 1))| ≤
        d * (d * L) * ‖γHat n w - γ0‖ ^ 2) := by
  set Φ : Fin d × Fin d → Vec d → X → ℝ := fun p g x =>
    dq N (fun g' x => dq N (fun g x => f g x a) g' p.1 x) g p.2 x with hΦ
  have hΦm : ∀ p, ∀ g ∈ N, Measurable (Φ p g) := fun p g hg =>
    measurable_dq N _ (fun g' hg' => measurable_dq N _ (fun g'' hg'' => P.meas_comp a g'' hg'') g' hg'
      p.1) g hg p.2
  have hU : ∀ p, ∃ δ > 0, WithProbabilityOne μ (fun n w => ∀ g, ‖g - γ0‖ < δ →
      |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, Φ p g (ξ i w) - ∫ ω, Φ p γ0 (ξ 0 ω) ∂μ| ≤ 1) := by
    intro p
    refine local_ulln μ ξ P.hξ P.hind P.hid N P.hN γ0 P.hγ0 (Φ p) (hΦm p) (D 0) P.hDint
      (fun i => ?_) ?_ 1 one_pos
    · filter_upwards [P.good i] with ω hω
      exact (contOn_second (fun g => f g (ξ i ω)) N P.hN hω.1 a p.1 p.2).congr fun g hg =>
        dq_second N P.hN f (ξ i ω) hω.1 a g hg p.1 p.2
    · filter_upwards [P.good 0] with ω hω g hg
      rw [hΦ]; simp only
      rw [dq_second N P.hN f (ξ 0 ω) hω.1 a g hg p.1 p.2]
      exact (abs_second_le (fun g => f g (ξ 0 ω)) N P.hN hω.1 g hg a p.1 p.2).trans (hω.2 g hg).2.2
  choose δf hδf hUf using hU
  obtain ⟨r, hr, hrN⟩ := Metric.isOpen_iff.1 P.hN γ0 P.hγ0
  obtain ⟨δ1, hδ1, hδ1le⟩ := exists_pos_le_finite δf hδf
  set δ := min δ1 r
  have hδ : 0 < δ := lt_min hδ1 hr
  set L : ℝ := ∑ p : Fin d × Fin d, (|∫ ω, Φ p γ0 (ξ 0 ω) ∂μ| + 1)
  have hL : 0 ≤ L := Finset.sum_nonneg fun p _ => by positivity
  have hLp : ∀ p, |∫ ω, Φ p γ0 (ξ 0 ω) ∂μ| + 1 ≤ L := fun p =>
    Finset.single_le_sum (f := fun p : Fin d × Fin d => |∫ ω, Φ p γ0 (ξ 0 ω) ∂μ| + 1)
      (fun p _ => by positivity) (Finset.mem_univ p)
  refine ⟨L, hL, ?_⟩
  have hev := wp1_and (wp1_and (wp1_forall _ hUf) (hγ δ hδ)) (wp1_ae P.goodAll)
  refine wp1_mono (fun n w hw => ?_) hev
  obtain ⟨⟨hH, hγn⟩, hg⟩ := hw
  set B := Metric.ball γ0 δ
  have hBN : B ⊆ N := fun g hg => hrN (Metric.ball_subset_ball (min_le_right _ _) hg)
  have hdiff : ∀ i, ∀ g ∈ B, DifferentiableAt ℝ (fun g => f g (ξ i w) a) g := fun i g hgB =>
    differentiableAt_pi.1 (((hg i).1.contDiffAt (P.hN.mem_nhds (hBN hgB))).differentiableAt
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)) a
  set F : Vec d → ℝ := fun g => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f g (ξ i w) a with hFdef
  have hFd : ∀ g ∈ B, DifferentiableAt ℝ F g := fun g hgB =>
    (mean_hasFDerivAt n (fun i g => f g (ξ i w) a) g fun i => hdiff i g hgB).differentiableAt
  have hFl : ∀ l, ∀ g ∈ B, (fun g => fderiv ℝ F g (Pi.single l 1)) =ᶠ[𝓝 g]
      fun g => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
        fderiv ℝ (fun g => f g (ξ i w) a) g (Pi.single l 1) := by
    intro l g hgB
    filter_upwards [Metric.isOpen_ball.mem_nhds hgB] with g' hg'
    exact mean_fderiv_apply n (fun i g => f g (ξ i w) a) g' (fun i => hdiff i g' hg') _
  have hd2 : ∀ i l, ∀ g ∈ B, DifferentiableAt ℝ
      (fun g => fderiv ℝ (fun g => f g (ξ i w) a) g (Pi.single l 1)) g := fun i l g hgB =>
    (second_partial (fun g => f g (ξ i w)) N P.hN (hg i).1 g (hBN hgB) a l l).1
  have hF2 : ∀ l, ∀ g ∈ B, DifferentiableAt ℝ (fun g => fderiv ℝ F g (Pi.single l 1)) g :=
    fun l g hgB => ((mean_hasFDerivAt n _ g fun i => hd2 i l g hgB).differentiableAt).congr_of_eventuallyEq
      (hFl l g hgB)
  have hHB : ∀ g ∈ B, ∀ l m,
      |fderiv ℝ (fun g => fderiv ℝ F g (Pi.single l 1)) g (Pi.single m 1)| ≤ L := by
    intro g hgB l m
    rw [(hFl l g hgB).fderiv_eq, mean_fderiv_apply n _ g (fun i => hd2 i l g hgB)]
    have hgδ : ‖g - γ0‖ < δf (l, m) := by
      have : dist g γ0 < δ := hgB
      rw [dist_eq_norm] at this
      exact lt_of_lt_of_le this ((min_le_left _ _).trans (hδ1le (l, m)))
    have h1 := hH (l, m) g hgδ
    have e : ∀ i, Φ (l, m) g (ξ i w) =
        fderiv ℝ (fun g => fderiv ℝ (fun g => f g (ξ i w) a) g (Pi.single l 1)) g (Pi.single m 1) :=
      fun i => dq_second N P.hN f (ξ i w) (hg i).1 a g (hBN hgB) l m
    simp only [e] at h1
    have := abs_sub_abs_le_abs_sub ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      fderiv ℝ (fun g => fderiv ℝ (fun g => f g (ξ i w) a) g (Pi.single l 1)) g (Pi.single m 1))
      (∫ ω, Φ (l, m) γ0 (ξ 0 ω) ∂μ)
    linarith [hLp (l, m)]
  have hγB : γHat n w ∈ B := by
    show dist (γHat n w) γ0 < δ; rw [dist_eq_norm]; exact hγn
  have hT := taylor2 F B Metric.isOpen_ball (convex_ball γ0 δ) hFd hF2 hL hHB hγB
    (Metric.mem_ball_self hδ)
  have hFl' : ∀ l, fderiv ℝ F (γHat n w) (Pi.single l 1) = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      fderiv ℝ (fun g => f g (ξ i w) a) (γHat n w) (Pi.single l 1) := fun l =>
    (hFl l _ hγB).eq_of_nhds
  simp only [hFl'] at hT
  have hnorm : ‖γ0 - γHat n w‖ = ‖γHat n w - γ0‖ := norm_sub_rev _ _
  rw [hnorm] at hT
  have hrw : |(n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (γHat n w) (ξ i w) a -
        (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f γ0 (ξ i w) a -
        ∑ l, (γHat n w - γ0) l * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          fderiv ℝ (fun g => f g (ξ i w) a) (γHat n w) (Pi.single l 1))| =
      |F γ0 - F (γHat n w) - ∑ l, (γ0 l - γHat n w l) * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
          fderiv ℝ (fun g => f g (ξ i w) a) (γHat n w) (Pi.single l 1))| := by
    rw [← abs_neg]; congr 1
    simp only [hFdef, Pi.sub_apply, neg_sub, sub_mul, Finset.sum_sub_distrib]; ring
  rw [hrw]
  exact hT

end IIDFam
end UnstructuredDemand.P2K

open MeasureTheory Filter Topology Matrix

namespace UnstructuredDemand.G4

lemma alg1 {g z m τ : ℕ} (s : ℝ) (R : Mat g g) (G : Mat z g) (Vi : Mat z z) (M : Fin τ → Mat m g)
    (Wi : Fin τ → Mat m m) (mh m0 : Vec z) (mth mt0 mb : Fin τ → Vec m) (e : Vec g) :
    s • (R *ᵥ ((G.transpose * Vi) *ᵥ mh + ∑ t, ((M t).transpose * Wi t) *ᵥ (mth t - mb t))) =
      (R * G.transpose * Vi) *ᵥ (s • m0) +
      ∑ t, (R * (M t).transpose * Wi t) *ᵥ (s • (mt0 t - mb t)) +
      (R * (G.transpose * Vi * G + ∑ t, (M t).transpose * Wi t * M t)) *ᵥ (s • e) +
      (R * G.transpose * Vi) *ᵥ (s • (mh - m0 - G *ᵥ e)) +
      ∑ t, (R * (M t).transpose * Wi t) *ᵥ (s • (mth t - mt0 t - M t *ᵥ e)) := by
  simp only [← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
    Matrix.add_mulVec, Matrix.mulVec_sum, Matrix.sum_mulVec, smul_add, smul_sub, Finset.smul_sum,
    Finset.sum_add_distrib, Finset.sum_sub_distrib, Matrix.mul_assoc]
  abel

lemma euclNorm_eq {d : ℕ} (x : Vec d) :
    euclNorm x = ‖(WithLp.toLp 2 x : EuclideanSpace ℝ (Fin d))‖ := by
  rw [EuclideanSpace.norm_eq]
  unfold euclNorm dotProduct
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [sq]

lemma euclNorm_nonneg {d : ℕ} (x : Vec d) : 0 ≤ euclNorm x := Real.sqrt_nonneg _

lemma euclNorm_sub_le {d : ℕ} (x y : Vec d) : |euclNorm x - euclNorm y| ≤ euclNorm (x - y) := by
  rw [euclNorm_eq, euclNorm_eq, euclNorm_eq, WithLp.toLp_sub]
  exact abs_norm_sub_norm_le _ _

lemma euclNorm_le {d : ℕ} (x : Vec d) : euclNorm x ≤ d * ‖x‖ := by
  unfold euclNorm
  rw [Real.sqrt_le_left (by positivity)]
  unfold dotProduct
  calc ∑ i, x i * x i ≤ ∑ _i : Fin d, ‖x‖ ^ 2 := by
        refine Finset.sum_le_sum fun i _ => ?_
        have h := norm_le_pi_norm x i
        rw [Real.norm_eq_abs] at h
        nlinarith [abs_nonneg (x i), abs_mul_abs_self (x i)]
    _ = d * ‖x‖ ^ 2 := by simp
    _ ≤ (d * ‖x‖) ^ 2 := by
        rcases Nat.eq_zero_or_pos d with hd | hd
        · simp [hd]
        · have : (1 : ℝ) ≤ d := by exact_mod_cast hd
          nlinarith [sq_nonneg ‖x‖]

lemma euclNorm_sq {d : ℕ} (x : Vec d) : euclNorm x ^ 2 = dotProduct x x := by
  unfold euclNorm
  rw [Real.sq_sqrt]
  unfold dotProduct
  exact Finset.sum_nonneg fun i _ => mul_self_nonneg _

lemma euclNorm_smul {d : ℕ} (c : ℝ) (x : Vec d) : euclNorm (c • x) = |c| * euclNorm x := by
  rw [euclNorm_eq, euclNorm_eq, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs]

lemma euclNorm_sqrt_sq {d : ℕ} (S H : Mat d d) (hS : S.transpose = S) (hSS : S * S = H) (v : Vec d) :
    euclNorm (S *ᵥ v) ^ 2 = quadForm H v := by
  rw [euclNorm_sq]
  unfold quadForm
  rw [← hSS, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hS,
    dotProduct_comm]

lemma mulVec_le_of_term {m k : ℕ} (B : Mat m k) (u : Vec k) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ i j, |B i j * u j| ≤ c) : ‖B *ᵥ u‖ ≤ k * c := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs, Matrix.mulVec, dotProduct]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc ∑ j, |B i j * u j| ≤ ∑ _j : Fin k, c := Finset.sum_le_sum fun j _ => h i j
    _ = k * c := by simp

lemma final_ineq1 (x y ε Cn : ℝ) (hε : 0 < ε) (hC : 0 ≤ Cn) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : |x - y| ≤ ε * Cn + ε / (1 + 2 * ε) * y) :
    (1 + ε) / (1 + 2 * ε) * (x - ε * Cn) ≤ y ∧ y ≤ (1 + 2 * ε) / (1 + ε) * (x + ε * Cn) := by
  have h2 : 0 < 1 + 2 * ε := by linarith
  have h1 : 0 < 1 + ε := by linarith
  rw [abs_le] at h
  obtain ⟨hlo, hhi⟩ := h
  have hδ : ε / (1 + 2 * ε) * y * (1 + 2 * ε) = ε * y := by field_simp
  constructor
  · have key : (x - ε * Cn) * (1 + 2 * ε) ≤ (1 + 3 * ε) * y := by nlinarith
    rw [div_mul_eq_mul_div, div_le_iff₀ h2]
    nlinarith [mul_nonneg hε.le hy, mul_nonneg (mul_nonneg hε.le hε.le) hy]
  · have key : (1 + ε) * y ≤ (x + ε * Cn) * (1 + 2 * ε) := by nlinarith
    rw [div_mul_eq_mul_div, le_div_iff₀ h1]
    nlinarith

end UnstructuredDemand.G4

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal

namespace UnstructuredDemand.G4

open UnstructuredDemand.P7 UnstructuredDemand.P2 UnstructuredDemand.P2K

section bp
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}

lemma BP_zero : BP μ (fun (_ : ℕ) (_ : Ω) => (0 : ℝ)) := fun η hη =>
  ⟨1, one_pos, Eventually.of_forall fun n => by
    have : {w : Ω | (1 : ℝ) ≤ |(0 : ℝ)|} = ∅ := by ext w; simp
    rw [this, measure_empty]; exact zero_le⟩

lemma BP_sum {ι : Type*} (s : Finset ι) {Y : ι → ℕ → Ω → ℝ} (h : ∀ i ∈ s, BP μ (Y i)) :
    BP μ (fun n w => ∑ i ∈ s, Y i n w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (BP_zero (μ := μ))
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma BP_of_le {Y Z : ℕ → Ω → ℝ} (hY : BP μ Y) (h : ∀ n w, |Z n w| ≤ |Y n w|) : BP μ Z := by
  intro η hη
  obtain ⟨K, hK, hev⟩ := hY η hη
  exact ⟨K, hK, hev.mono fun n hn => (measure_mono fun w hw => le_trans hw (h n w)).trans hn⟩

lemma BP_abs {Y : ℕ → Ω → ℝ} (hY : BP μ Y) : BP μ (fun n w => |Y n w|) :=
  BP_of_le hY fun n w => by rw [abs_abs]

lemma BP_wp1_le {Y : ℕ → Ω → ℝ} (hY : BP μ Y) {C : ℕ → ℝ} (hC : Tendsto C atTop atTop) {c : ℝ}
    (hc : 0 < c) : WithProbabilityOne μ (fun n w => |Y n w| ≤ c * C n) := by
  refine tendsto_zero_of_ofReal fun η hη => ?_
  obtain ⟨K, hK, hev⟩ := hY η hη
  filter_upwards [hev, hC.eventually_ge_atTop (K / c)] with n h1 h2
  refine (measure_mono fun w hw => ?_).trans h1
  simp only [Set.mem_setOf_eq, not_le] at hw ⊢
  have := (div_le_iff₀ hc).1 h2
  nlinarith

end bp

lemma abs_P2_le {p q : ℕ} (A : P2 p q) (i : Fin p) (j : Fin q) : |A i j| ≤ ‖A‖ := by
  have h1 := norm_le_pi_norm (A i) j
  have h2 := norm_le_pi_norm A i
  rw [Real.norm_eq_abs] at h1; linarith

section phi
variable {dγ dz dm τ : ℕ}
abbrev PhiT (dγ dz dm τ : ℕ) := P2 dγ dγ × P2 dγ dγ × P2 dγ dz × (Fin τ → P2 dγ dm)

lemma phi_T_le (x : PhiT dγ dz dm τ) (i j : Fin dγ) : |x.2.1 i j| ≤ ‖x‖ :=
  (abs_P2_le _ i j).trans ((norm_fst_le x.2).trans (norm_snd_le x))

lemma phi_P_le (x : PhiT dγ dz dm τ) (i : Fin dγ) (a : Fin dz) : |x.2.2.1 i a| ≤ ‖x‖ :=
  (abs_P2_le _ i a).trans ((norm_fst_le _).trans ((norm_snd_le _).trans (norm_snd_le x)))

lemma phi_Q_le (x : PhiT dγ dz dm τ) (t : Fin τ) (i : Fin dγ) (j : Fin dm) :
    |x.2.2.2 t i j| ≤ ‖x‖ :=
  (abs_P2_le _ i j).trans ((norm_le_pi_norm _ t).trans ((norm_snd_le _).trans
    ((norm_snd_le _).trans (norm_snd_le x))))

lemma phi_T_dist (x y : PhiT dγ dz dm τ) (i j : Fin dγ) : |x.2.1 i j - y.2.1 i j| ≤ dist x y := by
  rw [dist_eq_norm]; exact phi_T_le (x - y) i j

end phi

lemma outer_symm {m : ℕ} (x : Vec m) : (outer x x).transpose = outer x x := by
  ext i j; simp [outer, mul_comm]

lemma matrixMean_transpose {m n k : ℕ} (A : Fin k → Mat m n) :
    (matrixMean A).transpose = matrixMean (fun i => (A i).transpose) := by
  unfold matrixMean; rw [Matrix.transpose_smul, Matrix.transpose_sum]

lemma sandwich_symm {k g : ℕ} (G : Mat k g) (A : Mat k k) (hA : A.transpose = A) :
    (G.transpose * A * G).transpose = G.transpose * A * G := by
  rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hA, Matrix.mul_assoc]

section exp
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
variable {E : Case1Experiment Ω dγ dz dm dMarket τ} {μ : Measure Ω}

lemma VHat_symm (n : ℕ) (w : Ω) : (case1VHat E n w).transpose = case1VHat E n w := by
  unfold case1VHat; rw [Matrix.transpose_sub, matrixMean_transpose]; simp only [outer_symm]

lemma VHatMicro_symm (n : ℕ) (t : Fin τ) (w : Ω) :
    (case1VHatMicro E n t w).transpose = case1VHatMicro E n t w := by
  unfold case1VHatMicro
  rw [Matrix.transpose_smul, Matrix.transpose_sub, matrixMean_transpose]; simp only [outer_symm]

lemma HHat_symm (n : ℕ) (w : Ω) : (case1HHat E n w).transpose = case1HHat E n w := by
  unfold case1HHat
  rw [Matrix.transpose_add, Matrix.transpose_sum, sandwich_symm _ _ (inv_symm _ (VHat_symm n w))]
  congr 1
  exact Finset.sum_congr rfl fun t _ => sandwich_symm _ _ (inv_symm _ (VHatMicro_symm n t w))

variable [IsProbabilityMeasure μ]

lemma H_good (hA1 : Case1Assumption1 E μ) : ∃ ε0 : ℝ, 0 < ε0 ∧ ∀ᵐ w ∂μ, case1H E μ w ∈ Good ε0 := by
  have hsym := microCov_symm E μ hA1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hV, ε, hε, hae, -⟩ := hA1
  have hVs : (case1V E μ).transpose = case1V E μ := by
    have h := hV.1
    unfold Matrix.IsHermitian at h
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  refine ⟨ε, hε, ?_⟩
  filter_upwards [hae, hsym] with w hw hs
  refine ⟨?_, quad_ge_of_minEigenvalue _ ε hε hw.2⟩
  unfold case1H
  rw [Matrix.transpose_add, Matrix.transpose_sum, sandwich_symm _ _ (inv_symm _ hVs)]
  congr 1
  refine Finset.sum_congr rfl fun t _ => sandwich_symm _ _ (inv_symm _ ?_)
  rw [Matrix.transpose_smul, hs t]

end exp

end UnstructuredDemand.G4

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal

namespace UnstructuredDemand.G4

open UnstructuredDemand.P7 UnstructuredDemand.P2 UnstructuredDemand.P2K

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
variable {E : Case1Experiment Ω dγ dz dm dMarket τ} {μ : Measure Ω} [IsProbabilityMeasure μ]

lemma Kset_small (P : AggPack E μ) (hA1 : Case1Assumption1 E μ) (η : ℝ) (hη : 0 < η) :
    ∃ R ρ : ℝ, 0 < ρ ∧ μ {w | P.Yl w ∉ Kset R ρ} ≤ ENNReal.ofReal η := by
  have hYm := P.Yl_meas' hA1
  have hη3 : 0 < η / 3 := by positivity
  obtain ⟨R, hR, hRm⟩ := exists_large (μ := μ)
    ((continuous_norm.measurable.comp hYm).aemeasurable) hη3
  have hg1m : Measurable (fun w => (toM (P.Yl w).1).det * ∏ t, (toM ((P.Yl w).2.2.2.2.2 t)).det) := by
    have : Continuous (fun z : ZT dz dγ dm τ =>
        (toM z.1).det * ∏ t, (toM (z.2.2.2.2.2 t)).det) := by fun_prop
    exact this.measurable.comp hYm
  have hg2m : Measurable (fun w => (toM (Hz (P.Yl w))).det) := by
    have : Continuous (fun A : P2 dγ dγ => (toM A).det) := by fun_prop
    exact this.measurable.comp (measurable_Hz.comp hYm)
  have hVu := V_unit hA1
  obtain ⟨ρ1, hρ1, hρ1m⟩ := exists_small hg1m.aemeasurable
    ((P.ae_good hA1).mono fun w hw => mul_ne_zero hVu.ne_zero
      (Finset.prod_ne_zero_iff.2 fun t _ => (hw.2.1 t).ne_zero)) hη3
  obtain ⟨ρ2, hρ2, hρ2m⟩ := exists_small hg2m.aemeasurable
    ((P.ae_good hA1).mono fun w hw => hw.2.2.ne_zero) hη3
  refine ⟨R, min ρ1 ρ2, lt_min hρ1 hρ2, ?_⟩
  have hsub : {w | P.Yl w ∉ Kset R (min ρ1 ρ2)} ⊆ ({w | R ≤ |‖P.Yl w‖|} ∪
      {w | |(toM (P.Yl w).1).det * ∏ t, (toM ((P.Yl w).2.2.2.2.2 t)).det| < ρ1}) ∪
      {w | |(toM (Hz (P.Yl w))).det| < ρ2} := by
    intro w hw
    simp only [Kset, Set.mem_setOf_eq, not_and_or, not_le] at hw
    simp only [Set.mem_union, Set.mem_setOf_eq, abs_norm]
    rcases hw with h | h | h
    · exact Or.inl (Or.inl h.le)
    · exact Or.inl (Or.inr (lt_of_lt_of_le h (min_le_left _ _)))
    · exact Or.inr (lt_of_lt_of_le h (min_le_right _ _))
  calc μ {w | P.Yl w ∉ Kset R (min ρ1 ρ2)}
      ≤ μ {w | R ≤ |‖P.Yl w‖|} + μ {w | |(toM (P.Yl w).1).det *
          ∏ t, (toM ((P.Yl w).2.2.2.2.2 t)).det| < ρ1} +
        μ {w | |(toM (Hz (P.Yl w))).det| < ρ2} :=
        (measure_mono hsub).trans ((measure_union_le _ _).trans
          (add_le_add_left (measure_union_le _ _) _))
    _ ≤ ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) + ENNReal.ofReal (η / 3) :=
        add_le_add (add_le_add hRm hρ1m) hρ2m
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity)]
        ring_nf

lemma Kp_small (P : AggPack E μ) (hA1 : Case1Assumption1 E μ) {ε0 : ℝ}
    (hG : ∀ᵐ w ∂μ, case1H E μ w ∈ Good ε0) (η : ℝ) (hη : 0 < η) :
    ∃ R ρ : ℝ, 0 < ρ ∧ μ {w | P.Yl w ∉ Kp ε0 R ρ} ≤ ENNReal.ofReal η := by
  obtain ⟨R, ρ, hρ, hsm⟩ := Kset_small P hA1 η hη
  refine ⟨R, ρ, hρ, ?_⟩
  have hnull : μ {w | ¬ (toM (Hz (P.Yl w)) ∈ Good ε0)} = 0 := by
    refine ae_iff.1 ?_
    filter_upwards [P.Mt_ae, hG] with w h1 h2
    rw [P.Hz_Yl h1]; exact h2
  have hsub : {w | P.Yl w ∉ Kp ε0 R ρ} ⊆ {w | P.Yl w ∉ Kset R ρ} ∪
      {w | ¬ (toM (Hz (P.Yl w)) ∈ Good ε0)} := by
    intro w hw
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hc
    exact hw ⟨hc.1, hc.2⟩
  calc μ {w | P.Yl w ∉ Kp ε0 R ρ} ≤ μ {w | P.Yl w ∉ Kset R ρ} +
        μ {w | ¬ (toM (Hz (P.Yl w)) ∈ Good ε0)} := (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal η + 0 := add_le_add hsm hnull.le
    _ = ENNReal.ofReal η := add_zero _

section hat
variable (P : AggPack E μ) (hA1 : Case1Assumption1 E μ)
  (hγ : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖E.γHat n w - E.γ0‖ < δ))
  (hmc : ∀ t j k, TP μ (fun n w => case1VHatMicro E n t w j k - E.r t * E.microCov t w j k))
  {ε0 : ℝ} (hε0 : 0 < ε0) (hG : ∀ᵐ w ∂μ, case1H E μ w ∈ Good ε0)
include P hA1 hγ hmc hε0 hG

lemma Φ_close : ∀ κ : ℝ, 0 < κ →
    WithProbabilityOne μ (fun n w => dist (Φz (Yn E n w)) (Φz (P.Yl w)) < κ) := by
  refine cmt Φz (Yn E) P.Yl (P.Yn_close hA1 hγ hmc) fun η hη => ?_
  obtain ⟨R, ρ, hρ, hsm⟩ := Kp_small P hA1 hG η hη
  exact ⟨Kp ε0 R ρ, isCompact_Kp hρ, fun z hz => Φz_ca hε0 hρ hz, hsm⟩

lemma Φ_bp : BP μ (fun n w => ‖Φz (Yn E n w)‖) := by
  intro η hη
  obtain ⟨R, ρ, hρ, hsm⟩ := Kp_small P hA1 hG (η / 2) (half_pos hη)
  obtain ⟨M, hM⟩ := (isCompact_Kp (ε0 := ε0) (R := R) (dz := dz) (dγ := dγ) (dm := dm) (τ := τ)
    hρ).exists_bound_of_continuousOn (f := Φz)
    (fun z hz => (Φz_ca hε0 hρ hz).continuousWithinAt)
  have hM0 := le_max_right M 0
  refine ⟨max M 0 + 1, by linarith, ?_⟩
  filter_upwards [ev_le_of_tendsto (Φ_close P hA1 hγ hmc hε0 hG 1 one_pos) (half_pos hη)] with n hn
  have hsub : {w | max M 0 + 1 ≤ |‖Φz (Yn E n w)‖|} ⊆ {w | P.Yl w ∉ Kp ε0 R ρ} ∪
      {w | ¬ dist (Φz (Yn E n w)) (Φz (P.Yl w)) < 1} := by
    intro w hw
    by_contra hc
    simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not, abs_norm] at hc hw
    have h1 := hM _ hc.1
    have h2 := norm_sub_norm_le (Φz (Yn E n w)) (Φz (P.Yl w))
    rw [← dist_eq_norm] at h2
    linarith [le_max_left M 0, hc.2]
  calc _ ≤ μ {w | P.Yl w ∉ Kp ε0 R ρ} +
        μ {w | ¬ dist (Φz (Yn E n w)) (Φz (P.Yl w)) < 1} :=
        (measure_mono hsub).trans (measure_union_le _ _)
    _ ≤ ENNReal.ofReal (η / 2) + ENNReal.ofReal (η / 2) := add_le_add hsm hn
    _ = ENNReal.ofReal η := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]; ring_nf

end hat

lemma limit_facts (P : AggPack E μ) {ε0 : ℝ} (hε0 : 0 < ε0) (hG : ∀ᵐ w ∂μ, case1H E μ w ∈ Good ε0) :
    ∀ᵐ w ∂μ, toM (Hz (P.Yl w)) = case1H E μ w ∧ case1H E μ w ∈ Good ε0 ∧
    (toM (Tz (P.Yl w)) : Mat dγ dγ) = matrixSqrt (case1H E μ w) ∧
    (matrixSqrt (case1H E μ w)).transpose = matrixSqrt (case1H E μ w) ∧
    matrixSqrt (case1H E μ w) * matrixSqrt (case1H E μ w) = case1H E μ w := by
  filter_upwards [P.Mt_ae, hG] with w h1 h2
  have hH := P.Hz_Yl h1
  have hpd := pd_of_Good hε0 h2
  obtain ⟨-, -, hev⟩ := matrixSqrt_continuity (case1H E μ w) hpd
  obtain ⟨-, ⟨hSpd, hSS⟩, hRS, -⟩ := hev.self_of_nhdsWithin
    (show case1H E μ w ∈ {A : Mat dγ dγ | A.IsSymm} from h2.1)
  have hT : (toM (Tz (P.Yl w)) : Mat dγ dγ) =
      matrixInvSqrt (symmz (toM (Hz (P.Yl w)))) * toM (Hz (P.Yl w)) := rfl
  have hSt : (matrixSqrt (case1H E μ w)).transpose = matrixSqrt (case1H E μ w) := by
    have h := hSpd.1
    unfold Matrix.IsHermitian at h
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  refine ⟨hH, h2, ?_, hSt, hSS⟩
  rw [hT, hH, symmz_of _ h2.1]
  calc matrixInvSqrt (case1H E μ w) * case1H E μ w =
      matrixInvSqrt (case1H E μ w) * (matrixSqrt (case1H E μ w) * matrixSqrt (case1H E μ w)) := by
        rw [hSS]
    _ = matrixSqrt (case1H E μ w) := by rw [← Matrix.mul_assoc, hRS, Matrix.one_mul]

section taylor
variable (P : AggPack E μ)
  (hγ : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖E.γHat n w - E.γ0‖ < δ))
include P hγ

lemma mq (a : Fin dz) : ∃ L : ℝ, 0 ≤ L ∧ WithProbabilityOne μ (fun n w =>
    |aggregateAverage E n (E.γHat n w) w a - aggregateAverage E n E.γ0 w a -
      (case1GHat E n w *ᵥ (E.γHat n w - E.γ0)) a| ≤
      dγ * (dγ * L) * ‖E.γHat n w - E.γ0‖ ^ 2) := by
  obtain ⟨L, hL, hT⟩ := P.mFam.taylor_bd a E.γHat hγ
  obtain ⟨r, hr, hrN, hev⟩ := P.ev_ball hγ
  refine ⟨L, hL, wp1_mono (fun n w hw => ?_) (wp1_and hT hev)⟩
  obtain ⟨hT', hw⟩ := hw
  have hγN : E.γHat n w ∈ P.N := hrN (by rw [Metric.mem_ball, dist_eq_norm]; exact hw.1)
  have hs : ∀ l, case1GHat E n w a l = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
      fderiv ℝ (fun g => P.mF g (E.marketState i w) a) (E.γHat n w) (Pi.single l 1) := by
    intro l
    unfold case1GHat
    rw [matrixMean_range (fun i => jacobian (fun g => E.aggregateMoment i g w) (E.γHat n w)) n a l]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [jacobian]
    have hf : (fun g => E.aggregateMoment i g w) = fun g => P.mF g (E.marketState i w) := by
      funext g; exact P.hm i g w
    have hd := ((hw.2.2 i).contDiffAt (P.kFam.hN.mem_nhds hγN)).differentiableAt
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
    rw [hf, fderiv_comp_apply' _ _ hd]
  have hmv : (case1GHat E n w *ᵥ (E.γHat n w - E.γ0)) a =
      ∑ l, (E.γHat n w - E.γ0) l * case1GHat E n w a l := by
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.sum_congr rfl fun l _ => mul_comm _ _
  rw [hmv, P.avg_eq, P.avg_eq]
  simp only [hs]
  exact hT'

lemma mt_bd : WithProbabilityOne μ (fun n w => ∀ t j,
    |E.microModel t (E.γHat n w) w j - E.microModel t E.γ0 w j -
      (case1MHat E n t w *ᵥ (E.γHat n w - E.γ0)) j| ≤
      dγ * (dγ * P.Dt t w) * ‖E.γHat n w - E.γ0‖ ^ 2) := by
  obtain ⟨r, hr, hrN⟩ := Metric.isOpen_iff.1 P.kFam.hN E.γ0 P.kFam.hγ0
  refine wp1_mono (fun n w hw t j => ?_) (wp1_and (hγ r hr) (wp1_ae P.goodT))
  obtain ⟨he, hg⟩ := hw
  obtain ⟨hC2, hb⟩ := hg t
  have hB : ∀ x ∈ Metric.ball E.γ0 r, x ∈ P.N := fun x hx => hrN hx
  have hγN : E.γHat n w ∈ Metric.ball E.γ0 r := by rw [Metric.mem_ball, dist_eq_norm]; exact he
  have h0 : E.γ0 ∈ Metric.ball E.γ0 r := Metric.mem_ball_self hr
  have hL : 0 ≤ P.Dt t w := (norm_nonneg _).trans (hb E.γ0 P.kFam.hγ0).1
  have hdF : ∀ g ∈ Metric.ball E.γ0 r, DifferentiableAt ℝ (fun g => E.microModel t g w) g :=
    fun g hg => (hC2.contDiffAt (P.kFam.hN.mem_nhds (hB g hg))).differentiableAt
      (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
  have := taylor2 (fun g => E.microModel t g w j) (Metric.ball E.γ0 r) Metric.isOpen_ball
    (convex_ball _ _) (fun g hg => differentiableAt_pi.1 (hdF g hg) j)
    (fun l g hg => (second_partial _ P.N P.kFam.hN hC2 g (hB g hg) j l l).1) hL
    (fun g hg l m => (abs_second_le _ P.N P.kFam.hN hC2 g (hB g hg) j l m).trans
      (hb g (hB g hg)).2.2) hγN h0
  simp only [fderiv_comp_apply' (fun g => E.microModel t g w) _ (hdF _ hγN) j] at this
  have hsq : ‖E.γ0 - E.γHat n w‖ = ‖E.γHat n w - E.γ0‖ := norm_sub_rev _ _
  rw [hsq] at this
  have heq : E.microModel t (E.γHat n w) w j - E.microModel t E.γ0 w j -
      (case1MHat E n t w *ᵥ (E.γHat n w - E.γ0)) j =
      -(E.microModel t E.γ0 w j - E.microModel t (E.γHat n w) w j -
        ∑ l, (E.γ0 l - E.γHat n w l) *
          fderiv ℝ (fun g => E.microModel t g w) (E.γHat n w) (Pi.single l 1) j) := by
    have hmv : (case1MHat E n t w *ᵥ (E.γHat n w - E.γ0)) j = ∑ l,
        fderiv ℝ (fun g => E.microModel t g w) (E.γHat n w) (Pi.single l 1) j *
          (E.γHat n w l - E.γ0 l) := by
      simp only [Matrix.mulVec, dotProduct, case1MHat, jacobian, Pi.sub_apply]
    rw [hmv]
    have : ∀ l, (E.γ0 l - E.γHat n w l) *
        fderiv ℝ (fun g => E.microModel t g w) (E.γHat n w) (Pi.single l 1) j =
        -(fderiv ℝ (fun g => E.microModel t g w) (E.γHat n w) (Pi.single l 1) j *
          (E.γHat n w l - E.γ0 l)) := fun l => by ring
    rw [Finset.sum_congr rfl fun l _ => this l, Finset.sum_neg_distrib]
    ring
  rw [heq, abs_neg]
  exact this

end taylor

end UnstructuredDemand.G4

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal

namespace UnstructuredDemand.G4

open UnstructuredDemand.P7 UnstructuredDemand.P2 UnstructuredDemand.P2K

lemma mulVec_abs_le {m k : ℕ} (A : Mat m k) (u : Vec k) (B : ℝ) (hA : ∀ i j, |A i j| ≤ B)
    (i : Fin m) : |(A *ᵥ u) i| ≤ B * ∑ j, |u j| := by
  simp only [Matrix.mulVec, dotProduct]
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (hA i j) (abs_nonneg _)

lemma sum_abs_le_card {k : ℕ} (u : Vec k) : ∑ j, |u j| ≤ k * ‖u‖ := by
  calc ∑ j, |u j| ≤ ∑ _j : Fin k, ‖u‖ := Finset.sum_le_sum fun j _ => by
        have := norm_le_pi_norm u j; rwa [Real.norm_eq_abs] at this
    _ = k * ‖u‖ := by simp

lemma sum_smul_abs_le {k : ℕ} (s : ℝ) (hs : 0 ≤ s) (q : Vec k) (c : Fin k → ℝ)
    (h : ∀ a, |q a| ≤ c a) : ∑ a, |(s • q) a| ≤ s * ∑ a, c a := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hs]
  exact mul_le_mul_of_nonneg_left (h a) hs

variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}

noncomputable def lead (E : Case1Experiment Ω dγ dz dm dMarket τ) (n : ℕ) (w : Ω) : Vec dγ :=
  toM (Pz (Yn E n w)) *ᵥ (Real.sqrt n • aggregateAverage E n E.γ0 w) +
  ∑ t, toM (Qz (Yn E n w) t) *ᵥ (Real.sqrt n • (E.microModel t E.γ0 w - microBar E n t w))

variable {E : Case1Experiment Ω dγ dz dm dMarket τ} {μ : Measure Ω} [IsProbabilityMeasure μ]

section core
variable (P : AggPack E μ) (hA1 : Case1Assumption1 E μ)
  (hγ : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖E.γHat n w - E.γ0‖ < δ))
  (hmc : ∀ t j k, TP μ (fun n w => case1VHatMicro E n t w j k - E.r t * E.microCov t w j k))
  (hmt : ∀ t j, BP μ (fun n w => Real.sqrt n * (microBar E n t w j - E.microModel t E.γ0 w j)))
  {ε0 : ℝ} (hε0 : 0 < ε0) (hG : ∀ᵐ w ∂μ, case1H E μ w ∈ Good ε0)
include P hA1 hγ hmc hmt hε0 hG

lemma lead_bp (k : Fin dγ) : BP μ (fun n w => lead E n w k) := by
  have hB := Φ_bp P hA1 hγ hmc hε0 hG
  have ha : BP μ (fun n w => ∑ a, |(Real.sqrt n • aggregateAverage E n E.γ0 w) a|) :=
    BP_sum _ fun a _ => BP_of_le (P.tight_m a) fun n w => by
      simp only [abs_abs, Pi.smul_apply, smul_eq_mul, le_refl]
  have hb : ∀ t, BP μ (fun n w =>
      ∑ j, |(Real.sqrt n • (E.microModel t E.γ0 w - microBar E n t w)) j|) :=
    fun t => BP_sum _ fun j _ => BP_of_le (hmt t j) fun n w => by
      rw [abs_abs, Pi.smul_apply, smul_eq_mul, Pi.sub_apply,
        show Real.sqrt n * (E.microModel t E.γ0 w j - microBar E n t w j) =
          -(Real.sqrt n * (microBar E n t w j - E.microModel t E.γ0 w j)) by ring, abs_neg]
  have hZ := (hB.mul ha).add (BP_sum Finset.univ fun t _ => hB.mul (hb t))
  refine BP_of_le hZ fun n w => ?_
  refine le_trans ?_ (le_abs_self _)
  unfold lead
  rw [Pi.add_apply, Finset.sum_apply]
  refine (abs_add_le _ _).trans (add_le_add
    (mulVec_abs_le _ _ _ (fun i a => phi_P_le (Φz (Yn E n w)) i a) k) ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => ?_)
  exact mulVec_abs_le _ _ _ (fun i j => phi_Q_le (Φz (Yn E n w)) t i j) k

theorem core (C : ℕ → ℝ) (hC : Tendsto C atTop atTop) (ε δ : ℝ) (hε : 0 < ε) (hδ : 0 < δ) :
    WithProbabilityOne μ (fun n w =>
      |euclNorm ((Real.sqrt n) • Matrix.mulVec (matrixInvSqrt (case1HHat E n w))
          (case1Score E n w)) -
        euclNorm (Matrix.mulVec (matrixSqrt (case1H E μ w)) ((Real.sqrt n) • (E.γHat n w - E.γ0)))| ≤
        ε * C n + δ * euclNorm (Matrix.mulVec (matrixSqrt (case1H E μ w))
          ((Real.sqrt n) • (E.γHat n w - E.γ0)))) := by
  set D : ℝ := (dγ : ℝ) + 1 with hD
  have hD0 : 0 < D := by positivity
  have hsε0 : 0 < Real.sqrt ε0 := Real.sqrt_pos.2 hε0
  set κ : ℝ := δ * Real.sqrt ε0 / (D * D) with hκ
  have hκ0 : 0 < κ := by positivity
  choose L hL0 hLq using fun a => mq P hγ a
  have hDm : ∀ t, AEMeasurable (P.Dt t) μ := fun t => (P.hDt t).aestronglyMeasurable.aemeasurable
  have hΛm : AEMeasurable (fun w => (dγ : ℝ) * dγ * (∑ a, L a + ∑ t, (dm : ℝ) * |P.Dt t w|)) μ :=
    by fun_prop
  have hTe : TP μ (fun n w => ‖E.γHat n w - E.γ0‖) :=
    TP_iff_wp1.2 fun ε hε => wp1_mono (fun n w h => by rwa [abs_norm]) (hγ ε hε)
  have hX := TP_iff_wp1.1 ((Φ_bp P hA1 hγ hmc hε0 hG).mul_TP ((BP.single hΛm).mul_TP hTe)) κ hκ0
  have W1 := wp1_forall (fun k n w => |lead E n w k| ≤ ε / D * C n)
    fun k => BP_wp1_le (lead_bp P hA1 hγ hmc hmt hε0 hG k) hC (by positivity)
  have W2 := Φ_close P hA1 hγ hmc hε0 hG κ hκ0
  have W3 := wp1_forall _ hLq
  have W4 := mt_bd P hγ
  have W6 := wp1_ae (μ := μ) (limit_facts P hε0 hG)
  refine wp1_eventually ?_ (wp1_and W1 (wp1_and W2 (wp1_and W3 (wp1_and W4 (wp1_and hX W6)))))
  filter_upwards [hC.eventually_ge_atTop 0] with n hCn w hw
  obtain ⟨h1, h2, h3, h4, h5, -, hGw, hT, hSt, hSS⟩ := hw
  set s := Real.sqrt (n : ℝ) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  set e := E.γHat n w - E.γ0 with he
  set v := s • e with hv
  set S := matrixSqrt (case1H E μ w) with hS
  set Φn := Φz (Yn E n w) with hΦn
  set B := ‖Φn‖ with hB
  have hB0 : 0 ≤ B := norm_nonneg _
  have hnv : ‖v‖ = s * ‖e‖ := by rw [hv, norm_smul, Real.norm_of_nonneg hs0]
  have hR : (toM (Rz (Yn E n w)) : Mat dγ dγ) = matrixInvSqrt (case1HHat E n w) := by
    show matrixInvSqrt (symmz (case1HHat E n w)) = _
    rw [symmz_of _ (HHat_symm n w)]
  have hid := alg1 s (toM (Rz (Yn E n w))) (case1GHat E n w) (case1VHat E n w)⁻¹
    (fun t => case1MHat E n t w) (fun t => (case1VHatMicro E n t w)⁻¹)
    (aggregateAverage E n (E.γHat n w) w) (aggregateAverage E n E.γ0 w)
    (fun t => E.microModel t (E.γHat n w) w) (fun t => E.microModel t E.γ0 w)
    (fun t => microBar E n t w) e
  set q : Vec dz := aggregateAverage E n (E.γHat n w) w - aggregateAverage E n E.γ0 w -
    case1GHat E n w *ᵥ e with hq
  set qt : Fin τ → Vec dm := fun t => E.microModel t (E.γHat n w) w - E.microModel t E.γ0 w -
    case1MHat E n t w *ᵥ e with hqt
  have hx : s • (matrixInvSqrt (case1HHat E n w) *ᵥ case1Score E n w) =
      lead E n w + toM (Tz (Yn E n w)) *ᵥ v + toM (Pz (Yn E n w)) *ᵥ (s • q) +
        ∑ t, toM (Qz (Yn E n w) t) *ᵥ (s • qt t) := by
    rw [← hR]; exact hid
  set K : ℝ := (dγ : ℝ) * dγ * ‖e‖ ^ 2 with hK
  have hK0 : 0 ≤ K := by positivity
  have hq_b : ∀ a, |q a| ≤ K * L a := fun a => (h3 a).trans_eq (by rw [hK]; ring)
  have hqt_b : ∀ t j, |qt t j| ≤ K * |P.Dt t w| := fun t j => (h4 t j).trans (by
    rw [show (dγ : ℝ) * (dγ * P.Dt t w) * ‖e‖ ^ 2 = K * P.Dt t w by rw [hK]; ring]
    exact mul_le_mul_of_nonneg_left (le_abs_self _) hK0)
  have hXb : B * ((dγ : ℝ) * dγ * (∑ a, L a + ∑ t, (dm : ℝ) * |P.Dt t w|) * ‖e‖) ≤ κ :=
    (abs_lt.1 h5).2.le
  have hrem : ∀ k, |(toM (Pz (Yn E n w)) *ᵥ (s • q)) k +
      (∑ t, toM (Qz (Yn E n w) t) *ᵥ (s • qt t)) k| ≤ κ * ‖v‖ := by
    intro k
    have e1 : |(toM (Pz (Yn E n w)) *ᵥ (s • q)) k| ≤ B * (s * ∑ a, K * L a) :=
      (mulVec_abs_le _ _ _ (fun i a => phi_P_le Φn i a) k).trans
        (mul_le_mul_of_nonneg_left (sum_smul_abs_le s hs0 q _ hq_b) hB0)
    have e2 : ∀ t, |(toM (Qz (Yn E n w) t) *ᵥ (s • qt t)) k| ≤
        B * (s * ∑ _j : Fin dm, K * |P.Dt t w|) := fun t =>
      (mulVec_abs_le _ _ _ (fun i j => phi_Q_le Φn t i j) k).trans
        (mul_le_mul_of_nonneg_left (sum_smul_abs_le s hs0 (qt t) _ (hqt_b t)) hB0)
    have hsum : |(∑ t, toM (Qz (Yn E n w) t) *ᵥ (s • qt t)) k| ≤
        ∑ t, B * (s * ∑ _j : Fin dm, K * |P.Dt t w|) := by
      rw [Finset.sum_apply]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => e2 t)
    have hin : ∀ t, B * (s * ∑ _j : Fin dm, K * |P.Dt t w|) = (B * s * K) * ((dm : ℝ) * |P.Dt t w|) := by
      intro t
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
    have hfin : B * (s * ∑ a, K * L a) + ∑ t, B * (s * ∑ _j : Fin dm, K * |P.Dt t w|) =
        B * ((dγ : ℝ) * dγ * (∑ a, L a + ∑ t, (dm : ℝ) * |P.Dt t w|) * ‖e‖) * ‖v‖ := by
      rw [Finset.sum_congr rfl fun t _ => hin t, ← Finset.mul_sum, ← Finset.mul_sum, hnv, hK]
      ring
    calc _ ≤ B * (s * ∑ a, K * L a) + ∑ t, B * (s * ∑ _j : Fin dm, K * |P.Dt t w|) :=
          (abs_add_le _ _).trans (add_le_add e1 hsum)
      _ = _ := hfin
      _ ≤ κ * ‖v‖ := mul_le_mul_of_nonneg_right hXb (norm_nonneg _)
  have hdiff : ∀ k, (s • (matrixInvSqrt (case1HHat E n w) *ᵥ case1Score E n w) - S *ᵥ v) k =
      lead E n w k + ((toM (Tz (Yn E n w)) - S) *ᵥ v) k +
        ((toM (Pz (Yn E n w)) *ᵥ (s • q)) k + (∑ t, toM (Qz (Yn E n w) t) *ᵥ (s • qt t)) k) := by
    intro k; rw [hx, Matrix.sub_mulVec]; simp only [Pi.add_apply, Pi.sub_apply]; ring
  have hT_close : ∀ i j, |(toM (Tz (Yn E n w)) - S) i j| ≤ κ := by
    intro i j
    have h' : |toM (Tz (Yn E n w)) i j - toM (Tz (P.Yl w)) i j| ≤
        dist (Φz (Yn E n w)) (Φz (P.Yl w)) := phi_T_dist (Φz (Yn E n w)) (Φz (P.Yl w)) i j
    rw [hT] at h'
    rw [Matrix.sub_apply]; exact h'.trans h2.le
  have hcoord : ∀ k, |(s • (matrixInvSqrt (case1HHat E n w) *ᵥ case1Score E n w) - S *ᵥ v) k| ≤
      ε / D * C n + κ * D * ‖v‖ := by
    intro k
    rw [hdiff]
    have hTv : |((toM (Tz (Yn E n w)) - S) *ᵥ v) k| ≤ κ * (dγ * ‖v‖) :=
      (mulVec_abs_le _ _ _ hT_close k).trans (mul_le_mul_of_nonneg_left (sum_abs_le_card v) hκ0.le)
    have hl := h1 k
    have hr := hrem k
    have hDe : κ * D * ‖v‖ = κ * (dγ * ‖v‖) + κ * ‖v‖ := by rw [hD]; ring
    have := abs_add_three (lead E n w k) (((toM (Tz (Yn E n w)) - S) *ᵥ v) k)
      ((toM (Pz (Yn E n w)) *ᵥ (s • q)) k + (∑ t, toM (Qz (Yn E n w) t) *ᵥ (s • qt t)) k)
    linarith
  have hnorm : ‖s • (matrixInvSqrt (case1HHat E n w) *ᵥ case1Score E n w) - S *ᵥ v‖ ≤
      ε / D * C n + κ * D * ‖v‖ :=
    (pi_norm_le_iff_of_nonneg (by positivity)).2 fun k => by rw [Real.norm_eq_abs]; exact hcoord k
  have hy : Real.sqrt ε0 * ‖v‖ ≤ euclNorm (S *ᵥ v) := by
    have h1' : euclNorm (S *ᵥ v) ^ 2 = quadForm (case1H E μ w) v := euclNorm_sqrt_sq S _ hSt hSS v
    have h2' := hGw.2 v
    have h3' : (Real.sqrt ε0 * ‖v‖) ^ 2 = ε0 * ‖v‖ ^ 2 := by rw [mul_pow, Real.sq_sqrt hε0.le]
    have h4' := euclNorm_nonneg (S *ᵥ v)
    have h5' : 0 ≤ Real.sqrt ε0 * ‖v‖ := by positivity
    by_contra hc
    push_neg at hc
    nlinarith
  have hE : euclNorm (s • (matrixInvSqrt (case1HHat E n w) *ᵥ case1Score E n w) - S *ᵥ v) ≤
      D * ‖s • (matrixInvSqrt (case1HHat E n w) *ᵥ case1Score E n w) - S *ᵥ v‖ :=
    (euclNorm_le _).trans (mul_le_mul_of_nonneg_right (by rw [hD]; linarith) (norm_nonneg _))
  refine (euclNorm_sub_le _ _).trans (hE.trans ?_)
  have hκD : κ * D * D = δ * Real.sqrt ε0 := by rw [hκ]; field_simp
  calc D * ‖s • (matrixInvSqrt (case1HHat E n w) *ᵥ case1Score E n w) - S *ᵥ v‖ ≤
      D * (ε / D * C n + κ * D * ‖v‖) := mul_le_mul_of_nonneg_left hnorm hD0.le
    _ = ε * C n + δ * (Real.sqrt ε0 * ‖v‖) := by
        rw [mul_add, show D * (ε / D * C n) = ε * C n by field_simp,
          show D * (κ * D * ‖v‖) = (κ * D * D) * ‖v‖ by ring, hκD]; ring
    _ ≤ ε * C n + δ * euclNorm (S *ᵥ v) := by
        have := mul_le_mul_of_nonneg_left hy hδ.le
        linarith

end core

end UnstructuredDemand.G4

open MeasureTheory ProbabilityTheory Filter Topology Matrix
open scoped ENNReal

namespace UnstructuredDemand.G4

open UnstructuredDemand.P7 UnstructuredDemand.P2 UnstructuredDemand.P2K

lemma quad_le {d : ℕ} (A : Mat d d) (x : Vec d) (B : ℝ) (hB : 0 ≤ B) (hA : ∀ i j, |A i j| ≤ B) :
    quadForm A x ≤ d * d * B * ‖x‖ ^ 2 := by
  unfold quadForm dotProduct
  calc ∑ i, x i * (A *ᵥ x) i ≤ ∑ i, |x i| * (B * ∑ j, |x j|) :=
        Finset.sum_le_sum fun i _ => (le_abs_self _).trans (by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_left (mulVec_abs_le A x B hA i) (abs_nonneg _))
    _ = (∑ i, |x i|) * (B * ∑ j, |x j|) := by rw [Finset.sum_mul]
    _ ≤ (d * ‖x‖) * (B * (d * ‖x‖)) :=
        mul_le_mul (sum_abs_le_card x) (mul_le_mul_of_nonneg_left (sum_abs_le_card x) hB)
          (by positivity) (by positivity)
    _ = d * d * B * ‖x‖ ^ 2 := by ring

lemma minEig_v2_facts {d : ℕ} (hd : 0 < d) {ε0 : ℝ} (hε0 : 0 < ε0) (A : Mat d d)
    (hA : A ∈ Good ε0) :
    0 < minEigenvalue_v2 A ∧ ∀ x, minEigenvalue_v2 A * euclNorm x ^ 2 ≤ quadForm A x := by
  have hdR : (0 : ℝ) < d := Nat.cast_pos.2 hd
  have hlow : ∀ x : Vec d, euclNorm x = 1 → ε0 / (d * d) ≤ quadForm A x := by
    intro x hx
    have h1 := euclNorm_le x
    rw [hx] at h1
    have h2 := hA.2 x
    have h3 : 1 ≤ ((d : ℝ) * ‖x‖) ^ 2 := by nlinarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left h3 hε0.le,
      mul_le_mul_of_nonneg_right h2 (by positivity : (0 : ℝ) ≤ d * d)]
  have hne : Set.Nonempty {r : ℝ | ∃ x : Vec d, euclNorm x = 1 ∧ r = quadForm A x} :=
    ⟨_, Pi.single ⟨0, hd⟩ 1, by unfold euclNorm; rw [dotProduct_single]; simp, rfl⟩
  have hbdd : BddBelow {r : ℝ | ∃ x : Vec d, euclNorm x = 1 ∧ r = quadForm A x} :=
    ⟨ε0 / (d * d), by rintro r ⟨x, hx, rfl⟩; exact hlow x hx⟩
  have hlam : ε0 / (d * d) ≤ minEigenvalue_v2 A :=
    le_csInf hne (by rintro r ⟨x, hx, rfl⟩; exact hlow x hx)
  refine ⟨lt_of_lt_of_le (by positivity) hlam, fun x => ?_⟩
  by_cases hx : euclNorm x = 0
  · rw [hx]
    have := hA.2 x
    have : 0 ≤ ε0 * ‖x‖ ^ 2 := by positivity
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    linarith
  · have hc : 0 < euclNorm x := lt_of_le_of_ne (euclNorm_nonneg x) (Ne.symm hx)
    have hu : euclNorm ((euclNorm x)⁻¹ • x) = 1 := by
      rw [euclNorm_smul, abs_of_pos (inv_pos.2 hc)]; field_simp
    have hle : minEigenvalue_v2 A ≤ quadForm A ((euclNorm x)⁻¹ • x) := csInf_le hbdd ⟨_, hu, rfl⟩
    have hq : quadForm A ((euclNorm x)⁻¹ • x) = (euclNorm x)⁻¹ * (euclNorm x)⁻¹ * quadForm A x := by
      unfold quadForm
      simp only [Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
      ring
    rw [hq] at hle
    have := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℝ) ≤ euclNorm x ^ 2)
    calc _ ≤ _ := this
      _ = quadForm A x := by field_simp

end UnstructuredDemand.G4

open MeasureTheory Filter UnstructuredDemand UnstructuredDemand.P2K UnstructuredDemand.P7
  UnstructuredDemand.G4

theorem solution {Ω : Type*} [MeasurableSpace Ω] (dγ dz dm dMarket τ : ℕ)
    (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ]
    (hA1 : Case1Assumption1 E μ)
    (hγ : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0) (fun _ ↦ 1)) :
    ∀ C : ℕ → ℝ, Tendsto C atTop atTop → ∀ ε : ℝ, 0 < ε →
      WithProbabilityOne μ (fun n w ↦
        (1 + ε) / (1 + 2 * ε) * (Real.sqrt (case1LM1_v2 E n w) - ε * C n) ≤
          euclNorm (Matrix.mulVec (matrixSqrt (case1H E μ w))
            ((Real.sqrt n) • (E.γHat n w - E.γ0))) ∧
        euclNorm (Matrix.mulVec (matrixSqrt (case1H E μ w))
            ((Real.sqrt n) • (E.γHat n w - E.γ0))) ≤
          (1 + 2 * ε) / (1 + ε) * (Real.sqrt (case1LM1_v2 E n w) + ε * C n)) ∧
      WithProbabilityOne μ (fun n w ↦ case1LM1_v2 E n w ≤ (C n) ^ 2 →
        euclNorm ((Real.sqrt n) • (E.γHat n w - E.γ0)) ≤
          (1 + 2 * ε) * C n / Real.sqrt (minEigenvalue_v2 (case1H E μ w))) ∧
      (StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0)
          (fun n ↦ C n / Real.sqrt n) →
        WithProbabilityOne μ (fun n w ↦
          case1LM1_v2 E n w ≤ (1 + ε) ^ 2 * (C n) ^ 2)) := by
  obtain ⟨P⟩ := aggPack E μ hA1
  have hγ' : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖E.γHat n w - E.γ0‖ < δ) :=
    fun δ hδ => (stochLittleO_one_iff (μ := μ) _).1 hγ δ hδ
  have hmc : ∀ t j k, TP μ (fun n w => case1VHatMicro E n t w j k - E.r t * E.microCov t w j k) := by
    intro t j k
    have h := (case1_micro_asymptotics dγ dz dm dMarket τ E μ hA1 t).2 j k
    refine TP_iff_wp1.2 fun ε hε => wp1_mono (fun n w hw => ?_) (wp1_of_tim _ _ h ε hε)
    rw [Real.norm_eq_abs] at hw
    exact hw
  have hmt : ∀ t j, BP μ (fun n w => Real.sqrt n * (microBar E n t w j - E.microModel t E.γ0 w j)) :=
    fun t j => (case1_micro_asymptotics dγ dz dm dMarket τ E μ hA1 t).1 j
  obtain ⟨ε0, hε0, hG⟩ := H_good hA1
  have hsq : ∀ (n : ℕ) (w : Ω), Real.sqrt (case1LM1_v2 E n w) =
      euclNorm ((Real.sqrt n) • Matrix.mulVec (matrixInvSqrt (case1HHat E n w)) (case1Score E n w)) :=
    fun n w => by unfold case1LM1_v2; exact Real.sqrt_sq (euclNorm_nonneg _)
  intro C hC ε hε
  have hcore := core P hA1 hγ' hmc hmt hε0 hG C hC ε (ε / (1 + 2 * ε)) hε (by positivity)
  refine ⟨?_, ?_, ?_⟩
  · refine wp1_eventually ?_ hcore
    filter_upwards [hC.eventually_ge_atTop 0] with n hCn w hw
    rw [hsq]
    exact final_ineq1 _ _ ε (C n) hε hCn (euclNorm_nonneg _) (euclNorm_nonneg _) hw
  · refine wp1_eventually ?_ (wp1_and hcore (wp1_ae (μ := μ) (limit_facts P hε0 hG)))
    filter_upwards [hC.eventually_ge_atTop 0] with n hCn w hw hLM
    obtain ⟨hw, -, hGw, -, hSt, hSS⟩ := hw
    have hfi := (final_ineq1 _ _ ε (C n) hε hCn (euclNorm_nonneg _) (euclNorm_nonneg _) hw).2
    have hx : euclNorm ((Real.sqrt n) • Matrix.mulVec (matrixInvSqrt (case1HHat E n w))
        (case1Score E n w)) ≤ C n := by
      rw [← hsq]
      calc Real.sqrt (case1LM1_v2 E n w) ≤ Real.sqrt (C n ^ 2) := Real.sqrt_le_sqrt hLM
        _ = C n := Real.sqrt_sq hCn
    have h1 : (0 : ℝ) < 1 + ε := by linarith
    set y := euclNorm (Matrix.mulVec (matrixSqrt (case1H E μ w))
      ((Real.sqrt n) • (E.γHat n w - E.γ0))) with hy
    have hyb : y ≤ (1 + 2 * ε) * C n := by
      refine hfi.trans ?_
      calc (1 + 2 * ε) / (1 + ε) * (euclNorm ((Real.sqrt n) • Matrix.mulVec
            (matrixInvSqrt (case1HHat E n w)) (case1Score E n w)) + ε * C n) ≤
            (1 + 2 * ε) / (1 + ε) * (C n + ε * C n) :=
            mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ = (1 + 2 * ε) * C n := by field_simp
    rcases Nat.eq_zero_or_pos dγ with hd | hd
    · have h0 : euclNorm ((Real.sqrt n) • (E.γHat n w - E.γ0)) = 0 := by
        unfold euclNorm dotProduct
        have : IsEmpty (Fin dγ) := by rw [hd]; infer_instance
        simp
      rw [h0]
      exact div_nonneg (mul_nonneg (by linarith) hCn) (Real.sqrt_nonneg _)
    · obtain ⟨hlam, hlamq⟩ := minEig_v2_facts hd hε0 _ hGw
      have hq := euclNorm_sqrt_sq _ _ hSt hSS ((Real.sqrt n) • (E.γHat n w - E.γ0))
      rw [← hy] at hq
      have h2 := hlamq ((Real.sqrt n) • (E.γHat n w - E.γ0))
      rw [← hq] at h2
      set u := euclNorm ((Real.sqrt n) • (E.γHat n w - E.γ0)) with hu
      have hu0 : 0 ≤ u := euclNorm_nonneg _
      have hy0 : 0 ≤ y := euclNorm_nonneg _
      have hsl := Real.sqrt_pos.2 hlam
      have h3 : u * Real.sqrt (minEigenvalue_v2 (case1H E μ w)) ≤ y := by
        have h4 : (u * Real.sqrt (minEigenvalue_v2 (case1H E μ w))) ^ 2 =
            minEigenvalue_v2 (case1H E μ w) * u ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hlam.le]; ring
        have h5 : 0 ≤ u * Real.sqrt (minEigenvalue_v2 (case1H E μ w)) := by positivity
        by_contra hc
        push_neg at hc
        nlinarith
      rw [le_div_iff₀ hsl]
      linarith
  · intro hlo
    have hr : TP μ (fun n w => ‖(C n / Real.sqrt n)⁻¹ • (E.γHat n w - E.γ0)‖) :=
      TP_iff_wp1.2 fun η hη => wp1_mono (fun n w h => by rw [abs_norm]; simpa using h)
        (wp1_of_tim _ _ hlo η hη)
    have hZm : AEMeasurable (fun w => (dγ : ℝ) * dγ * ‖Hz (P.Yl w)‖ + 1) μ :=
      (((continuous_norm.measurable.comp (measurable_Hz.comp (P.Yl_meas' hA1))).const_mul _).add_const
        _).aemeasurable
    have hW := TP_iff_wp1.1 ((BP.single hZm).mul_TP (hr.mul_BP hr.bp)) ((ε / 4) ^ 2) (by positivity)
    have hc2 := core P hA1 hγ' hmc hmt hε0 hG C hC (ε / 2) 1 (half_pos hε) one_pos
    refine wp1_eventually ?_ (wp1_and hc2 (wp1_and hW (wp1_ae (μ := μ) (limit_facts P hε0 hG))))
    filter_upwards [hC.eventually_gt_atTop 0] with n hCn w hw
    obtain ⟨hcw, hZ, hHz, -, -, hSt, hSS⟩ := hw
    set e := E.γHat n w - E.γ0 with he
    set v := Real.sqrt n • e with hv
    set y := euclNorm (Matrix.mulVec (matrixSqrt (case1H E μ w)) v) with hy
    set x := euclNorm ((Real.sqrt n) • Matrix.mulVec (matrixInvSqrt (case1HHat E n w))
      (case1Score E n w)) with hx
    set Zw := (dγ : ℝ) * dγ * ‖Hz (P.Yl w)‖ + 1 with hZw
    have hrv : ‖(C n / Real.sqrt n)⁻¹ • e‖ = ‖v‖ / C n := by
      rw [norm_smul, inv_div, Real.norm_of_nonneg (div_nonneg (Real.sqrt_nonneg _) hCn.le), hv,
        norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      ring
    rw [hrv] at hZ
    have hZb : Zw * (‖v‖ / C n * (‖v‖ / C n)) < (ε / 4) ^ 2 := (abs_lt.1 hZ).2
    have hyq : y ^ 2 ≤ Zw * ‖v‖ ^ 2 := by
      rw [hy, euclNorm_sqrt_sq _ _ hSt hSS v]
      have hB : ∀ i j, |case1H E μ w i j| ≤ ‖Hz (P.Yl w)‖ := fun i j => by
        rw [← hHz]; exact abs_P2_le _ i j
      have := quad_le (case1H E μ w) v _ (norm_nonneg _) hB
      have : 0 ≤ ‖v‖ ^ 2 := by positivity
      nlinarith
    have hy2 : y ^ 2 < (ε / 4 * C n) ^ 2 := by
      have e1 : Zw * ‖v‖ ^ 2 = Zw * (‖v‖ / C n * (‖v‖ / C n)) * C n ^ 2 := by
        field_simp
      have e2 : Zw * (‖v‖ / C n * (‖v‖ / C n)) * C n ^ 2 < (ε / 4) ^ 2 * C n ^ 2 :=
        mul_lt_mul_of_pos_right hZb (by positivity)
      rw [mul_pow]; linarith
    have hy0 : 0 ≤ y := euclNorm_nonneg _
    have hyC : y ≤ ε / 4 * C n := by
      by_contra hc; push_neg at hc
      have : 0 ≤ ε / 4 * C n := by positivity
      nlinarith
    have hxb : x ≤ ε * C n := by
      have := (abs_le.1 hcw).2
      linarith
    have hx0 : 0 ≤ x := euclNorm_nonneg _
    show x ^ 2 ≤ (1 + ε) ^ 2 * C n ^ 2
    rw [← mul_pow]
    exact pow_le_pow_left₀ hx0 (by nlinarith) 2

