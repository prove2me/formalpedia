-- Prove2me | solution 1 for UnstructuredDemand.C1.case1_expansion_explicit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:49:13.473946+00:00
-- url     : https://prove2.me/submissions/57f23a97-0404-4806-bf2f-c6f234ba4f36

import Mathlib
import Definitions.hex_6f.hex_22.Def_UnstructuredDemand_Asymptotics
import Theorems.hex_3f.hex_23.Thm_UnstructuredDemand_local_ulln
import Definitions.hex_81.hex_8e.Def_UnstructuredDemand_Case1
import Theorems.hex_73.hex_18.Thm_UnstructuredDemand_case1_micro_asymptotics

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.deprecated false
set_option linter.style.longLine false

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
/-- Convergence to zero in (outer) probability. -/
def TP (μ : Measure Ω) (Y : ℕ → Ω → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => μ {w | ε ≤ |Y n w|}) atTop (𝓝 0)
/-- Boundedness in (outer) probability. -/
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
/-- A deterministic sequence tending to zero. -/
lemma TP.det {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) : TP μ (fun n _ => a n) := by
  intro ε hε
  have : ∀ᶠ n in atTop, |a n| < ε := by
    have h0 : Tendsto (fun n => |a n|) atTop (𝓝 0) := by simpa using ha.abs
    exact h0.eventually (Iio_mem_nhds hε)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [this] with n hn
  have : {w : Ω | ε ≤ |a n|} = ∅ := by ext w; simp [not_le.2 hn]
  simp [this]
/-- A bounded deterministic sequence. -/
lemma BP.det {a : ℕ → ℝ} {C : ℝ} (ha : ∀ᶠ n in atTop, |a n| ≤ C) : BP μ (fun n _ => a n) := by
  intro η hη
  refine ⟨|C| + 1, by positivity, ?_⟩
  filter_upwards [ha] with n hn
  have : {w : Ω | |C| + 1 ≤ |a n|} = ∅ := by
    ext w; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_le]
    linarith [le_abs_self C]
  simp [this]
/-- A single a.e.-measurable random variable is bounded in probability. -/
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
/-- `TP` of the difference gives convergence in measure. -/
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
/-- Convergence in probability gives closeness with probability tending to one. -/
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
/-- The `k`-th point on the ray from `g` in direction `e_l`. -/
noncomputable def stepv (g : Vec d) (l : Fin d) (k : ℕ) : Vec d :=
  g + ((k : ℝ) + 1)⁻¹ • (Pi.single l 1 : Vec d)
open Classical in
/-- Difference-quotient surrogate of the directional derivative `∂_l f(g, x)`; it is
measurable in `x` whenever every `f g'` (`g' ∈ N`) is. -/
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
/-- Consequences of `γ̂ - γ0 = o_p(n^{-1/4})`. -/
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
/-- The local ULLN evaluated at a consistent estimator. -/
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
/-- Second-order Taylor bound from bounded second partial derivatives. -/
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
/-- Second partials of a component of a `C²` vector map. -/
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
/-- The difference-quotient surrogates agree with the true partials on `N`. -/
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
/-- An i.i.d. family of `C²` vector functions with a square-integrable envelope. -/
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
/-- ULLN for the value of a component, at `γ̂`. -/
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
/-- ULLN for the difference-quotient surrogate of a first partial, at `γ̂`. -/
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
/-- ULLN for products of components of two families, at `γ̂`. -/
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
/-- `√n`-tightness of a centred component average at `γ0`. -/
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
/-- Second-order Taylor remainder of the sample mean, at `γ̂`, scaled by `√n`. -/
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
/-- Continuous mapping for convergence in probability toward a random limit, via compact
sets carrying most of the limit's mass. -/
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
/-- `quadForm A (A⁻¹ z) = quadForm A⁻¹ z` and `x ⬝ A (A⁻¹ z) = x ⬝ z`. -/
lemma quad_inv (A : Mat m m) (hA : A.transpose = A) (hu : IsUnit A.det) (z : Vec m) :
    quadForm A (A⁻¹.mulVec z) = quadForm A⁻¹ z := by
  unfold quadForm
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec, dotProduct_comm]
lemma dot_inv (A : Mat m m) (hu : IsUnit A.det) (x z : Vec m) :
    dotProduct x (A.mulVec (A⁻¹.mulVec z)) = dotProduct x z := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
/-- The constrained minimization behind Proposition 2. -/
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
/-- A positive bottom Rayleigh quotient gives positive definiteness. -/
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
/-- Proposition 2, second part: the weights (31) minimize the class variance. -/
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
/-- Everything we use from the aggregate part and the micro-model envelope of Assumption 1. -/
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
/-- The difference-quotient surrogate of the micro Jacobian at `γ0`; it is `ℳ`-measurable
and agrees with `case1M` almost surely. -/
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
/-- `H` from the primitives and given inverses of `V` and the `W_t`. -/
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
/-- The inverse-insertion map. -/
noncomputable def ιΦ (z : ZT dz dγ dm τ) : ZT dz dγ dm τ × P2 dz dz × (Fin τ → P2 dm dm) × P2 dγ dγ :=
  (z, minv z.1, fun t => minv (z.2.2.2.2.2 t),
    minv (HΦ (z, minv z.1, fun t => minv (z.2.2.2.2.2 t))))
noncomputable def Ψ (z : ZT dz dγ dm τ) : OutT dz dm τ := OΦ (ιΦ z)
/-- The `H` matrix attached to the primitives. -/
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
/-- Orthogonality of the weights: `k - Gᵀ c - Σ Mᵀ d = 0` whenever `H(z)` is invertible. -/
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
/-- The primitive estimators, as a point of `ZT`. -/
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
/-- The limit of the primitive estimators. -/
noncomputable def Yl (P : AggPack E μ) (w : Ω) : ZT dz dγ dm τ :=
  (case1V E μ, case1G E μ, case1K E μ, case1KGradientMean E μ,
    fun t => P.Mt t w, fun t => E.r t • E.microCov t w)
/-- The limiting weights `c = V⁻¹(K + G H⁻¹ h)` and `d_t = (r_t Σ_t)⁻¹ M_t H⁻¹ h`. -/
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
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.P2K
open UnstructuredDemand.P7 UnstructuredDemand.P2
lemma mean_split {q : ℕ} (n : ℕ) (x : ℕ → ℝ) (y : ℕ → Vec q) (c : Vec q) :
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (x i - dotProduct c (y i)) =
      (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, x i -
        ∑ a, c a * ((n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, y i a) := by
  simp only [dotProduct, Finset.sum_sub_distrib, mul_sub, Finset.mul_sum]
  rw [Finset.sum_comm (s := Finset.range n)]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun i _ => by ring
lemma mean_const (n : ℕ) (hn : 1 ≤ n) (x : ℕ → ℝ) (κ : ℝ) :
    (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, (x i - κ) = (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, x i - κ := by
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_sub]
  have : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  field_simp
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
variable {E : Case1Experiment Ω dγ dz dm dMarket τ} {μ : Measure Ω} [IsProbabilityMeasure μ]
lemma est_eq (n : ℕ) (w : Ω) : case1BiasCorrected E n w =
    kAverage E n (E.γHat n w) w - ∑ a, case1cHat E n w a * aggregateAverage E n (E.γHat n w) w a +
      ∑ t, ∑ j, case1dHat E n t w j * (microBar E n t w j - E.microModel t (E.γHat n w) w j) := by
  unfold case1BiasCorrected
  rw [scalarMean_range (fun i => E.marketK i (E.γHat n w) w -
    dotProduct (case1cHat E n w) (E.aggregateMoment i (E.γHat n w) w)) n, mean_split]
  unfold kAverage
  rw [scalarMean_range (fun i => E.marketK i (E.γHat n w) w) n]
  congr 2
  · refine Finset.sum_congr rfl fun a _ => ?_
    unfold aggregateAverage
    rw [vecMean_range (fun i => E.aggregateMoment i (E.γHat n w) w) n a]
lemma lin_eq (n : ℕ) (hn : 1 ≤ n) (w : Ω) (c : Vec dz) :
    scalarMean (fun i : Fin n ↦ E.marketK i E.γ0 w - case1Kappa0 E μ -
      dotProduct c (E.aggregateMoment i E.γ0 w)) =
    kAverage E n E.γ0 w - case1Kappa0 E μ - ∑ a, c a * aggregateAverage E n E.γ0 w a := by
  rw [scalarMean_range (fun i => E.marketK i E.γ0 w - case1Kappa0 E μ -
    dotProduct c (E.aggregateMoment i E.γ0 w)) n, mean_split, mean_const n hn]
  unfold kAverage
  rw [scalarMean_range (fun i => E.marketK i E.γ0 w) n]
  congr 1
  refine Finset.sum_congr rfl fun a _ => ?_
  unfold aggregateAverage
  rw [vecMean_range (fun i => E.aggregateMoment i E.γ0 w) n a]
lemma orth_hat (n : ℕ) (w : Ω) (hu : IsUnit (case1HHat E n w).det) (e : Vec dγ) :
    ∑ l, e l * case1KGradHat E n w l =
      ∑ a, case1cHat E n w a * ∑ l, e l * case1GHat E n w a l +
        ∑ t, ∑ j, case1dHat E n t w j * ∑ l, e l * case1MHat E n t w j l := by
  have h := orth_alg (Yn E n w) hu
  rw [Ψ_Yn] at h
  have hl : ∀ l, case1KGradHat E n w l = ∑ a, case1GHat E n w a l * case1cHat E n w a +
      ∑ t, ∑ j, case1MHat E n t w j l * case1dHat E n t w j := by
    intro l
    have := congrFun h l
    simp only [Pi.sub_apply, Pi.zero_apply, Finset.sum_apply, Matrix.mulVec, dotProduct,
      Matrix.transpose_apply] at this
    change case1KGradHat E n w l - ∑ a, case1GHat E n w a l * case1cHat E n w a -
      ∑ t, ∑ j, case1MHat E n t w j l * case1dHat E n t w j = 0 at this
    linarith
  simp only [hl, mul_add, Finset.mul_sum, Finset.sum_add_distrib]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin dγ))) (t := (Finset.univ : Finset (Fin dz)))]
  congr 1
  · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun l _ => by ring
  · rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin dγ))) (t := (Finset.univ : Finset (Fin τ)))]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm (s := (Finset.univ : Finset (Fin dγ))) (t := (Finset.univ : Finset (Fin dm)))]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun l _ => by ring
end UnstructuredDemand.P2K
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.P2K
open UnstructuredDemand.P7 UnstructuredDemand.P2
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
variable {E : Case1Experiment Ω dγ dz dm dMarket τ} {μ : Measure Ω} [IsProbabilityMeasure μ]
/-- The remainder of the linear expansion, written as a sum of five small terms. -/
noncomputable def remT (E : Case1Experiment Ω dγ dz dm dMarket τ) (c : Vec dz) (d : Fin τ → Vec dm)
    (n : ℕ) (w : Ω) : ℝ :=
  Real.sqrt n * (kAverage E n (E.γHat n w) w - kAverage E n E.γ0 w -
      ∑ l, (E.γHat n w - E.γ0) l * case1KGradHat E n w l)
    - ∑ a, case1cHat E n w a * (Real.sqrt n * (aggregateAverage E n (E.γHat n w) w a -
      aggregateAverage E n E.γ0 w a - ∑ l, (E.γHat n w - E.γ0) l * case1GHat E n w a l))
    - ∑ t, ∑ j, case1dHat E n t w j * (Real.sqrt n * (E.microModel t (E.γHat n w) w j -
      E.microModel t E.γ0 w j - ∑ l, (E.γHat n w - E.γ0) l * case1MHat E n t w j l))
    - ∑ a, (case1cHat E n w a - c a) * (Real.sqrt n * aggregateAverage E n E.γ0 w a)
    + ∑ t, ∑ j, (case1dHat E n t w j - d t j) *
      (Real.sqrt n * (microBar E n t w j - E.microModel t E.γ0 w j))
lemma remT_eq (n : ℕ) (hn : 1 ≤ n) (w : Ω) (hu : IsUnit (case1HHat E n w).det)
    (c : Vec dz) (d : Fin τ → Vec dm) :
    Real.sqrt n * (case1BiasCorrected E n w - case1Kappa0 E μ) -
      ((n : ℝ) / Real.sqrt n) * scalarMean (fun i : Fin n ↦
        E.marketK i E.γ0 w - case1Kappa0 E μ - dotProduct c (E.aggregateMoment i E.γ0 w)) -
      Real.sqrt n * ∑ t : Fin τ, dotProduct (d t) (microBar E n t w - E.microModel t E.γ0 w) =
    remT E c d n w := by
  have ho := orth_hat n w hu (E.γHat n w - E.γ0)
  set s := Real.sqrt n
  have hb1 : ∑ a, case1cHat E n w a * (s * (aggregateAverage E n (E.γHat n w) w a -
      aggregateAverage E n E.γ0 w a - ∑ l, (E.γHat n w - E.γ0) l * case1GHat E n w a l)) +
      ∑ a, (case1cHat E n w a - c a) * (s * aggregateAverage E n E.γ0 w a) =
      s * (∑ a, case1cHat E n w a * aggregateAverage E n (E.γHat n w) w a -
        ∑ a, c a * aggregateAverage E n E.γ0 w a -
        ∑ a, case1cHat E n w a * ∑ l, (E.γHat n w - E.γ0) l * case1GHat E n w a l) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by ring
  have hb2 : ∑ t, ∑ j, case1dHat E n t w j * (s * (E.microModel t (E.γHat n w) w j -
      E.microModel t E.γ0 w j - ∑ l, (E.γHat n w - E.γ0) l * case1MHat E n t w j l)) -
      ∑ t, ∑ j, (case1dHat E n t w j - d t j) *
        (s * (microBar E n t w j - E.microModel t E.γ0 w j)) =
      s * (-(∑ t, ∑ j, case1dHat E n t w j * (microBar E n t w j - E.microModel t (E.γHat n w) w j)) +
        ∑ t, ∑ j, d t j * (microBar E n t w j - E.microModel t E.γ0 w j) -
        ∑ t, ∑ j, case1dHat E n t w j * ∑ l, (E.γHat n w - E.γ0) l * case1MHat E n t w j l) := by
    rw [← Finset.sum_sub_distrib]
    conv_rhs => rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← Finset.sum_sub_distrib]
    conv_rhs => rw [← Finset.sum_neg_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [est_eq, lin_eq n hn w c, Real.div_sqrt]
  unfold remT
  rw [ho]
  simp only [dotProduct, Pi.sub_apply] at hb1 hb2 ⊢
  linear_combination hb1 + hb2
namespace AggPack
section hat
variable (P : AggPack E μ) (hA1 : Case1Assumption1 E μ)
  (hγ : ∀ δ : ℝ, 0 < δ → WithProbabilityOne μ (fun n w => ‖E.γHat n w - E.γ0‖ < δ))
  (hγ2 : TP μ (fun n w => Real.sqrt n * ‖E.γHat n w - E.γ0‖ ^ 2))
  (hmc : ∀ t j k, TP μ (fun n w => case1VHatMicro E n t w j k - E.r t * E.microCov t w j k))
  (hmt : ∀ t j, BP μ (fun n w => Real.sqrt n * (microBar E n t w j - E.microModel t E.γ0 w j)))
include P hA1 hγ hγ2 hmc hmt
theorem tp_remT : TP μ (fun n w => remT E (P.cW w) (P.dW w) n w) := by
  have hcB : ∀ a, BP μ (fun n w => case1cHat E n w a) := fun a => by
    have hm : Measurable (fun w => P.cW w a) := (measurable_pi_apply a).comp
      (measurable_fst.comp (measurable_Ψ.comp (P.Yl_meas' hA1)))
    refine ((P.tp_c hA1 hγ hmc a).bp.add (BP.single hm.aemeasurable)).congr
      (Eventually.of_forall fun n w => ?_)
    ring
  have hdB : ∀ t j, BP μ (fun n w => case1dHat E n t w j) := fun t j => by
    have hm : Measurable (fun w => P.dW w t j) := (measurable_pi_apply j).comp
      ((measurable_pi_apply t).comp (measurable_fst.comp (measurable_snd.comp
        (measurable_Ψ.comp (P.Yl_meas' hA1)))))
    refine ((P.tp_d hA1 hγ hmc t j).bp.add (BP.single hm.aemeasurable)).congr
      (Eventually.of_forall fun n w => ?_)
    ring
  unfold remT
  exact ((((P.tay_k hγ hγ2).sub (TP.sum Finset.univ fun a _ => (hcB a).mul_TP (P.tay_m hγ hγ2 a))).sub
    (TP.sum Finset.univ fun t _ => TP.sum Finset.univ fun j _ =>
      (hdB t j).mul_TP (P.tay_t hγ hγ2 t j))).sub
    (TP.sum Finset.univ fun a _ => (P.tp_c hA1 hγ hmc a).mul_BP (P.tight_m a))).add
    (TP.sum Finset.univ fun t _ => TP.sum Finset.univ fun j _ =>
      (P.tp_d hA1 hγ hmc t j).mul_BP (hmt t j))
theorem expansion : HasCase1LinearExpansion E μ (case1BiasCorrected E) P.cW P.dW := by
  have hR := (P.tp_remT hA1 hγ hγ2 hmc hmt).congr_wp1 (wp1_eventually
    ((eventually_ge_atTop 1).mono fun n hn w hw => (remT_eq (μ := μ) n hn w hw _ _).symm)
    (P.wp1_HHat_unit hA1 hγ hmc))
  unfold HasCase1LinearExpansion
  rw [stochLittleO_one_iff]
  intro ε hε
  refine wp1_mono (fun n w h => ?_) (TP_iff_wp1.1 hR ε hε)
  rw [Real.norm_eq_abs]
  exact h
end hat
end AggPack
theorem in_class_of (hA1 : Case1Assumption1 E μ)
    (hγ : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0) (inversePowerRate (1 / 4)))
    (hmc : ∀ t j k, TP μ (fun n w => case1VHatMicro E n t w j k - E.r t * E.microCov t w j k))
    (hmt : ∀ t j, BP μ (fun n w => Real.sqrt n * (microBar E n t w j - E.microModel t E.γ0 w j))) :
    InCase1EstimatorClass E μ (case1BiasCorrected E) := by
  obtain ⟨P⟩ := aggPack E μ hA1
  obtain ⟨h1, h2⟩ := rate_facts E.γHat E.γ0 hγ
  exact ⟨P.cW, P.dW, P.orth hA1, P.expansion hA1 h1 h2 hmc hmt⟩
end UnstructuredDemand.P2K
open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal
namespace UnstructuredDemand.C1
open UnstructuredDemand.P2K UnstructuredDemand.P7 UnstructuredDemand.P2
/-- Equality case of the constrained minimization: the explicit weights attain (27). -/
theorem min_variance_eq {dz dm dγ τ : ℕ} (V : Mat dz dz) (G : Mat dz dγ) (K : Vec dz)
    (gk : Vec dγ) (M : Fin τ → Mat dm dγ) (W : Fin τ → Mat dm dm)
    (hVs : V.transpose = V) (hVu : IsUnit V.det)
    (hWs : ∀ t, (W t).transpose = W t) (hWu : ∀ t, IsUnit (W t).det)
    (hHu : IsUnit (G.transpose * V⁻¹ * G + ∑ t, (M t).transpose * (W t)⁻¹ * M t).det) :
    quadForm V (V⁻¹.mulVec (K + G.mulVec ((G.transpose * V⁻¹ * G +
        ∑ t, (M t).transpose * (W t)⁻¹ * M t)⁻¹.mulVec (gk - (G.transpose * V⁻¹).mulVec K)))) -
      2 * dotProduct (V⁻¹.mulVec (K + G.mulVec ((G.transpose * V⁻¹ * G +
        ∑ t, (M t).transpose * (W t)⁻¹ * M t)⁻¹.mulVec (gk - (G.transpose * V⁻¹).mulVec K)))) K +
      ∑ t, quadForm (W t) ((W t)⁻¹.mulVec ((M t).mulVec ((G.transpose * V⁻¹ * G +
        ∑ t, (M t).transpose * (W t)⁻¹ * M t)⁻¹.mulVec (gk - (G.transpose * V⁻¹).mulVec K)))) =
    quadForm (G.transpose * V⁻¹ * G + ∑ t, (M t).transpose * (W t)⁻¹ * M t)⁻¹
        (gk - (G.transpose * V⁻¹).mulVec K) - quadForm V⁻¹ K := by
  set H := G.transpose * V⁻¹ * G + ∑ t, (M t).transpose * (W t)⁻¹ * M t with hH
  set h := gk - (G.transpose * V⁻¹).mulVec K with hh
  set lv := H⁻¹.mulVec h with hl
  have hHl : H.mulVec lv = h := by
    rw [hl, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hHu, Matrix.one_mulVec]
  have hVis : (V⁻¹).transpose = V⁻¹ := inv_symm V hVs
  have e1 : quadForm V (V⁻¹.mulVec (K + G.mulVec lv)) = quadForm V⁻¹ (K + G.mulVec lv) :=
    quad_inv V hVs hVu _
  have e2 : ∀ t, quadForm (W t) ((W t)⁻¹.mulVec ((M t).mulVec lv)) =
      quadForm (W t)⁻¹ ((M t).mulVec lv) := fun t => quad_inv (W t) (hWs t) (hWu t) _
  have e3 : dotProduct (V⁻¹.mulVec (K + G.mulVec lv)) K = dotProduct (K + G.mulVec lv) (V⁻¹.mulVec K) := by
    rw [dotProduct_comm, dot_mulVec_symm V⁻¹ hVis]
  have e4 : quadForm V⁻¹ (K + G.mulVec lv) = quadForm V⁻¹ K +
      2 * dotProduct (G.mulVec lv) (V⁻¹.mulVec K) + quadForm V⁻¹ (G.mulVec lv) := by
    unfold quadForm
    rw [Matrix.mulVec_add, dotProduct_add, add_dotProduct, add_dotProduct,
      dot_mulVec_symm V⁻¹ hVis K (G.mulVec lv)]
    ring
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
  have hfinal : quadForm H⁻¹ h = dotProduct h lv := rfl
  have hlh : dotProduct lv (H.mulVec lv) = dotProduct h lv := by
    rw [hHl, dotProduct_comm]
  have hK : quadForm V⁻¹ K = dotProduct K (V⁻¹.mulVec K) := rfl
  rw [e1, e3, e4, Finset.sum_congr rfl fun t _ => e2 t, hfinal, add_dotProduct]
  linarith [hquadH, hlh]
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
theorem case1_expansion_explicit (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA1 : Case1Assumption1 E μ)
    (hγ : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0) (inversePowerRate (1 / 4))) :
    ∃ (c : Ω → Vec dz) (d : Ω → Fin τ → Vec dm),
      Case1OrthogonalWeights E μ c d ∧ HasCase1LinearExpansion E μ (case1BiasCorrected E) c d ∧
      case1ClassVariance E μ c d =ᵐ[μ] case1Variance E μ := by
  obtain ⟨P⟩ := aggPack E μ hA1
  obtain ⟨h1, h2⟩ := rate_facts E.γHat E.γ0 hγ
  have hmc : ∀ t j k, TP μ (fun n w => case1VHatMicro E n t w j k - E.r t * E.microCov t w j k) := by
    intro t j k
    have h := (case1_micro_asymptotics dγ dz dm dMarket τ E μ hA1 t).2 j k
    refine TP_iff_wp1.2 fun ε hε => wp1_mono (fun n w hw => ?_) (wp1_of_tim _ _ h ε hε)
    rw [Real.norm_eq_abs] at hw
    exact hw
  have hmt : ∀ t j, BP μ (fun n w => Real.sqrt n * (microBar E n t w j - E.microModel t E.γ0 w j)) :=
    fun t j => (case1_micro_asymptotics dγ dz dm dMarket τ E μ hA1 t).1 j
  refine ⟨P.cW, P.dW, P.orth hA1, P.expansion hA1 h1 h2 hmc hmt, ?_⟩
  have hsym := microCov_symm E μ hA1
  have hgood := P.ae_good hA1
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hVpd, ε, hε, hae, hr⟩ := hA1
  have hVs : (case1V E μ).transpose = case1V E μ := by
    have h := hVpd.1
    unfold Matrix.IsHermitian at h
    rwa [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  filter_upwards [hsym, hgood] with w hs hw
  have key := min_variance_eq (case1V E μ) (case1G E μ) (case1K E μ) (case1KGradientMean E μ)
    (fun t => case1M E t w) (fun t => (E.r t) • E.microCov t w) hVs
    (isUnit_of_quad_pos _ hVpd.2)
    (fun t => by rw [Matrix.transpose_smul, hs t]) hw.2.1
    (by have := hw.2.2; rw [P.Hz_Yl hw.1] at this; exact this)
  have hc : P.cW w = (case1V E μ)⁻¹.mulVec (case1K E μ + (case1G E μ).mulVec
      ((case1H E μ w)⁻¹.mulVec (case1h E μ))) := by
    show (OΦ (ιΦ (P.Yl w))).1 = _
    simp only [OΦ, ιΦ]
    rw [← Matrix.mulVec_mulVec]
    have : toM (minv (HΦ (P.Yl w, minv (P.Yl w).1, fun t => minv ((P.Yl w).2.2.2.2.2 t)))) =
        (case1H E μ w)⁻¹ := by
      show (toM (Hz (P.Yl w)))⁻¹ = _
      rw [P.Hz_Yl hw.1]
    rw [this]
    rfl
  have hd : ∀ t, P.dW w t = ((E.r t) • E.microCov t w)⁻¹.mulVec ((case1M E t w).mulVec
      ((case1H E μ w)⁻¹.mulVec (case1h E μ))) := by
    intro t
    show (OΦ (ιΦ (P.Yl w))).2.1 t = _
    simp only [OΦ, ιΦ]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
    have : toM (minv (HΦ (P.Yl w, minv (P.Yl w).1, fun t => minv ((P.Yl w).2.2.2.2.2 t)))) =
        (case1H E μ w)⁻¹ := by
      show (toM (Hz (P.Yl w)))⁻¹ = _
      rw [P.Hz_Yl hw.1]
    rw [this, ← hw.1 t]
    rfl
  unfold case1ClassVariance case1Variance
  rw [hc]
  simp only [hd, ← quadForm_smul_mat]
  have eH : case1H E μ w = (case1G E μ).transpose * (case1V E μ)⁻¹ * case1G E μ +
      ∑ t, (case1M E t w).transpose * ((E.r t) • E.microCov t w)⁻¹ * case1M E t w := rfl
  have eh : case1h E μ = case1KGradientMean E μ -
      ((case1G E μ).transpose * (case1V E μ)⁻¹).mulVec (case1K E μ) := rfl
  rw [eH, eh] at *
  linarith [key]
end UnstructuredDemand.C1

open UnstructuredDemand


open MeasureTheory ProbabilityTheory Filter Topology


theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {dγ dz dm dMarket τ : ℕ}
    (E : Case1Experiment Ω dγ dz dm dMarket τ) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (hA1 : Case1Assumption1 E μ)
    (hγ : StochLittleO μ (fun n w ↦ E.γHat n w - E.γ0) (inversePowerRate (1 / 4))) :
    ∃ (c : Ω → Vec dz) (d : Ω → Fin τ → Vec dm),
      Case1OrthogonalWeights E μ c d ∧ HasCase1LinearExpansion E μ (case1BiasCorrected E) c d ∧
      case1ClassVariance E μ c d =ᵐ[μ] case1Variance E μ := by
  exact UnstructuredDemand.C1.case1_expansion_explicit E μ hA1 hγ


