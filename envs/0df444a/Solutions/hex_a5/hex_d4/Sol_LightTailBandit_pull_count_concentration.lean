-- Prove2me | solution 1 for LightTailBandit.pull_count_concentration
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:57:48.384236+00:00
-- url     : https://prove2.me/submissions/85973742-deb1-473a-8972-dc8c390bd6cc

import Mathlib
import Definitions.hex_19.hex_c3.Def_FoundationsRL_Bandits_pullCount
import Definitions.hex_97.hex_77.Def_LightTailBandit_IsNoiseModel
import Definitions.hex_51.hex_e3.Def_LightTailBandit_reward
import Definitions.hex_f2.hex_2c.Def_LightTailBandit_pseudoRegret
import Definitions.hex_56.hex_01.Def_LightTailBandit_rad
import Definitions.hex_ac.hex_77.Def_LightTailBandit_IsUCBRun
import Definitions.hex_94.hex_1d.Def_LightTailBandit_IsSERun
import Definitions.hex_56.hex_6f.Def_LightTailBandit_goodEvent

open MeasureTheory ProbabilityTheory FoundationsRL.Bandits LightTailBandit
open scoped ENNReal

namespace M449

lemma meas_eval {Ω : Type*} {K : ℕ} {m : MeasurableSpace Ω} (f : Fin K → Ω → ℝ) (c : Ω → Fin K)
    (hf : ∀ k, Measurable[m] (f k)) (hc : Measurable[m] c) :
    Measurable[m] (fun ω => f (c ω) ω) := by
  have : (fun ω => f (c ω) ω) = fun ω => ∑ k, (c ⁻¹' {k}).indicator (f k) ω := by
    funext ω
    rw [Finset.sum_eq_single (c ω)]
    · simp
    · intro b _ hb; simp [Set.indicator, Ne.symm hb]
    · simp
  rw [this]
  exact Finset.measurable_sum _ (fun k _ => (hf k).indicator (hc (measurableSet_singleton k)))

lemma step {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) {K T : ℕ} {σ : ℝ}
    (ε : ℕ → Fin K → Ω → ℝ) (hε : IsNoiseModel μ ℱ T σ ε) (m : ℕ) (hm : m < T)
    (f : Ω → ℝ≥0∞) (hf : Measurable[ℱ m] f) (c : Ω → Fin K) (hc : Measurable[ℱ m] c) (l : ℝ) :
    ∫⁻ ω, f ω * ENNReal.ofReal (Real.exp (l * ε m (c ω) ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp (σ ^ 2 * l ^ 2 / 2)) * ∫⁻ ω, f ω ∂μ := by
  have h1 : ∀ ω, f ω * ENNReal.ofReal (Real.exp (l * ε m (c ω) ω)) =
      ∑ k, (c ⁻¹' {k}).indicator f ω * ENNReal.ofReal (Real.exp (l * ε m k ω)) := by
    intro ω
    rw [Finset.sum_eq_single (c ω)]
    · simp
    · intro b _ hb; simp [Set.indicator, Ne.symm hb]
    · simp
  have hfi : ∀ k, Measurable[ℱ m] ((c ⁻¹' {k}).indicator f) :=
    fun k => hf.indicator (hc (measurableSet_singleton k))
  have hεm : ∀ k, Measurable (ε m k) := fun k => (hε.measurable m hm k).mono (ℱ.le _) le_rfl
  have hg : ∀ k, Measurable[MeasurableSpace.comap (ε m k) inferInstance]
      (fun ω => ENNReal.ofReal (Real.exp (l * ε m k ω))) := by
    intro k
    have : Measurable (fun x : ℝ => ENNReal.ofReal (Real.exp (l * x))) := by fun_prop
    exact this.comp (Measurable.of_comap_le le_rfl)
  have hM : ∀ k, ∫⁻ ω, ENNReal.ofReal (Real.exp (l * ε m k ω)) ∂μ ≤
      ENNReal.ofReal (Real.exp (σ ^ 2 * l ^ 2 / 2)) := by
    intro k
    have hs := hε.subgaussian m hm k
    rw [← ofReal_integral_eq_lintegral_ofReal (hs.integrable_exp_mul l)
      (Filter.Eventually.of_forall (fun _ => (Real.exp_pos _).le))]
    apply ENNReal.ofReal_le_ofReal
    have := hs.mgf_le l
    rw [Real.coe_toNNReal _ (sq_nonneg σ)] at this
    exact this
  calc ∫⁻ ω, f ω * ENNReal.ofReal (Real.exp (l * ε m (c ω) ω)) ∂μ
      = ∑ k, ∫⁻ ω, (c ⁻¹' {k}).indicator f ω * ENNReal.ofReal (Real.exp (l * ε m k ω)) ∂μ := by
        simp_rw [h1]
        rw [lintegral_finsetSum]
        intro k _
        exact ((hfi k).mono (ℱ.le _) le_rfl).mul ((hg k).mono (hεm k).comap_le le_rfl)
    _ = ∑ k, (∫⁻ ω, (c ⁻¹' {k}).indicator f ω ∂μ) *
          ∫⁻ ω, ENNReal.ofReal (Real.exp (l * ε m k ω)) ∂μ := by
        refine Finset.sum_congr rfl (fun k _ => ?_)
        exact lintegral_mul_eq_lintegral_mul_lintegral_of_independent_measurableSpace
          (ℱ.le m) (hεm k).comap_le (hε.indep m hm k).symm (hfi k) (hg k)
    _ ≤ ∑ k, (∫⁻ ω, (c ⁻¹' {k}).indicator f ω ∂μ) *
          ENNReal.ofReal (Real.exp (σ ^ 2 * l ^ 2 / 2)) := by
        gcongr with k; exact hM k
    _ = ENNReal.ofReal (Real.exp (σ ^ 2 * l ^ 2 / 2)) * ∫⁻ ω, f ω ∂μ := by
        rw [← Finset.sum_mul, mul_comm, ← lintegral_finsetSum]
        · congr 1
          apply lintegral_congr; intro ω
          rw [Finset.sum_eq_single (c ω)]
          · simp
          · intro b _ hb; simp [Set.indicator, Ne.symm hb]
          · simp
        · intro k _; exact (hfi k).mono (ℱ.le _) le_rfl


open Classical in
lemma super {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) {K T : ℕ} {σ : ℝ}
    (ε : ℕ → Fin K → Ω → ℝ) (hε : IsNoiseModel μ ℱ T σ ε)
    (c : ℕ → Ω → Fin K) (hc : ∀ t < T, Measurable[ℱ t] (c t))
    (B : ℕ → Set Ω) (hB : ∀ t < T, MeasurableSet[ℱ t] (B t)) (l : ℝ) :
    ∀ m ≤ T, Measurable[ℱ m] (fun ω => ENNReal.ofReal (Real.exp (∑ t ∈ Finset.range m,
        (if ω ∈ B t then l * ε t (c t ω) ω - σ ^ 2 * l ^ 2 / 2 else 0)))) ∧
      ∫⁻ ω, ENNReal.ofReal (Real.exp (∑ t ∈ Finset.range m,
        (if ω ∈ B t then l * ε t (c t ω) ω - σ ^ 2 * l ^ 2 / 2 else 0))) ∂μ ≤ 1 := by
  intro m
  induction m with
  | zero => intro _; simp
  | succ m ih =>
    intro hm
    have hmT : m < T := hm
    obtain ⟨hmeas, hint⟩ := ih hmT.le
    set f := fun ω => ENNReal.ofReal (Real.exp (∑ t ∈ Finset.range m,
        (if ω ∈ B t then l * ε t (c t ω) ω - σ ^ 2 * l ^ 2 / 2 else 0))) with hfdef
    set q := σ ^ 2 * l ^ 2 / 2 with hq
    have hdec : ∀ ω, ENNReal.ofReal (Real.exp (∑ t ∈ Finset.range (m+1),
        (if ω ∈ B t then l * ε t (c t ω) ω - q else 0))) =
        (B m)ᶜ.indicator f ω + ((B m).indicator f ω * ENNReal.ofReal (Real.exp (-q))) *
          ENNReal.ofReal (Real.exp (l * ε m (c m ω) ω)) := by
      intro ω
      rw [Finset.sum_range_succ, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
      by_cases hω : ω ∈ B m
      · simp only [hω, if_true, Set.indicator_of_mem hω, Set.indicator_of_notMem
          (Set.notMem_compl_iff.mpr hω), zero_add, hfdef]
        rw [sub_eq_add_neg, Real.exp_add, ENNReal.ofReal_mul (Real.exp_pos _).le]
        ring
      · simp [hω, hfdef]
    have hBm : MeasurableSet[ℱ m] (B m) := hB m hmT
    refine ⟨?_, ?_⟩
    · have hfm : Measurable[ℱ (m+1)] f := hmeas.mono (ℱ.mono (Nat.le_succ m)) le_rfl
      have hBm' : MeasurableSet[ℱ (m+1)] (B m) := ℱ.mono (Nat.le_succ m) _ hBm
      have : (fun ω => ENNReal.ofReal (Real.exp (∑ t ∈ Finset.range (m+1),
        (if ω ∈ B t then l * ε t (c t ω) ω - q else 0)))) = fun ω =>
        (B m)ᶜ.indicator f ω + ((B m).indicator f ω * ENNReal.ofReal (Real.exp (-q))) *
          ENNReal.ofReal (Real.exp (l * ε m (c m ω) ω)) := funext hdec
      rw [this]
      have h2 : Measurable[ℱ (m+1)] (fun ω => l * ε m (c m ω) ω) := by
        have := meas_eval (m := ℱ (m+1)) (ε m) (c m) (fun k => hε.measurable m hmT k)
          ((hc m hmT).mono (ℱ.mono (Nat.le_succ m)) le_rfl)
        exact this.const_mul l
      refine ((hfm.indicator hBm'.compl)).add ?_
      refine ((hfm.indicator hBm').mul measurable_const).mul ?_
      exact ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp h2)
    · simp_rw [hdec]
      have hfm0 : Measurable f := hmeas.mono (ℱ.le m) le_rfl
      rw [lintegral_add_left (hfm0.indicator (ℱ.le m _ hBm).compl)]
      have hst := step μ ℱ ε hε m hmT (fun ω => (B m).indicator f ω * ENNReal.ofReal (Real.exp (-q)))
        ((hmeas.indicator hBm).mul measurable_const) (c m) (hc m hmT) l
      calc ∫⁻ ω, (B m)ᶜ.indicator f ω ∂μ + ∫⁻ ω, (B m).indicator f ω *
            ENNReal.ofReal (Real.exp (-q)) * ENNReal.ofReal (Real.exp (l * ε m (c m ω) ω)) ∂μ
          ≤ ∫⁻ ω, (B m)ᶜ.indicator f ω ∂μ + ENNReal.ofReal (Real.exp (σ ^ 2 * l ^ 2 / 2)) *
            ∫⁻ ω, (B m).indicator f ω * ENNReal.ofReal (Real.exp (-q)) ∂μ := by gcongr
        _ = ∫⁻ ω, (B m)ᶜ.indicator f ω ∂μ + ∫⁻ ω, (B m).indicator f ω ∂μ := by
          rw [lintegral_mul_const _ (hfm0.indicator (ℱ.le m _ hBm)), ← mul_assoc, mul_comm _ (∫⁻ _, _ ∂μ), mul_assoc,
            ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← hq]
          simp
        _ = ∫⁻ ω, f ω ∂μ := by
          rw [lintegral_indicator (ℱ.le m _ hBm).compl, lintegral_indicator (ℱ.le m _ hBm),
            add_comm, lintegral_add_compl _ (ℱ.le m _ hBm)]
        _ ≤ 1 := hint


open Classical in
lemma chern {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) {K T : ℕ} {σ : ℝ}
    (ε : ℕ → Fin K → Ω → ℝ) (hε : IsNoiseModel μ ℱ T σ ε)
    (c : ℕ → Ω → Fin K) (hc : ∀ t < T, Measurable[ℱ t] (c t))
    (B : ℕ → Set Ω) (hB : ∀ t < T, MeasurableSet[ℱ t] (B t)) (l v : ℝ) (E : Set Ω)
    (hE : ∀ ω ∈ E, v ≤ l * (∑ t ∈ Finset.range T, if ω ∈ B t then ε t (c t ω) ω else 0) -
      σ ^ 2 * l ^ 2 / 2 * (∑ t ∈ Finset.range T, if ω ∈ B t then (1:ℝ) else 0)) :
    μ.real E ≤ Real.exp (-v) := by
  obtain ⟨hmeas, hint⟩ := super μ ℱ ε hε c hc B hB l T le_rfl
  set G := fun ω => ENNReal.ofReal (Real.exp (∑ t ∈ Finset.range T,
        (if ω ∈ B t then l * ε t (c t ω) ω - σ ^ 2 * l ^ 2 / 2 else 0))) with hG
  have hsum : ∀ ω, (∑ t ∈ Finset.range T,
        (if ω ∈ B t then l * ε t (c t ω) ω - σ ^ 2 * l ^ 2 / 2 else 0)) =
      l * (∑ t ∈ Finset.range T, if ω ∈ B t then ε t (c t ω) ω else 0) -
      σ ^ 2 * l ^ 2 / 2 * (∑ t ∈ Finset.range T, if ω ∈ B t then (1:ℝ) else 0) := by
    intro ω
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    split_ifs <;> ring
  have hsub : E ⊆ {ω | ENNReal.ofReal (Real.exp v) ≤ G ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, hG]
    apply ENNReal.ofReal_le_ofReal
    apply Real.exp_le_exp.mpr
    rw [hsum]; exact hE ω hω
  have h1 : ENNReal.ofReal (Real.exp v) * μ E ≤ 1 :=
    calc ENNReal.ofReal (Real.exp v) * μ E
        ≤ ENNReal.ofReal (Real.exp v) * μ {ω | ENNReal.ofReal (Real.exp v) ≤ G ω} := by
          gcongr
      _ ≤ ∫⁻ ω, G ω ∂μ :=
          mul_meas_ge_le_lintegral₀ (hmeas.mono (ℱ.le T) le_rfl).aemeasurable _
      _ ≤ 1 := hint
  have h2 : μ E ≤ ENNReal.ofReal (Real.exp (-v)) := by
    have hpos : ENNReal.ofReal (Real.exp v) ≠ 0 := by simp [Real.exp_pos]
    have hfin : ENNReal.ofReal (Real.exp v) ≠ ⊤ := ENNReal.ofReal_ne_top
    rw [mul_comm] at h1
    have := (ENNReal.le_div_iff_mul_le (Or.inl hpos) (Or.inl hfin)).mpr h1
    calc μ E ≤ 1 / ENNReal.ofReal (Real.exp v) := this
      _ = ENNReal.ofReal (Real.exp (-v)) := by
        rw [Real.exp_neg, ENNReal.ofReal_inv_of_pos (Real.exp_pos _), one_div]
  unfold Measure.real
  calc (μ E).toReal ≤ (ENNReal.ofReal (Real.exp (-v))).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top h2
    _ = Real.exp (-v) := ENNReal.toReal_ofReal (Real.exp_pos _).le

open Classical in
lemma tails {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) {K T : ℕ} {σ : ℝ} (hσ : 0 < σ)
    (ε : ℕ → Fin K → Ω → ℝ) (hε : IsNoiseModel μ ℱ T σ ε)
    (c : ℕ → Ω → Fin K) (hc : ∀ t < T, Measurable[ℱ t] (c t))
    (B : ℕ → Set Ω) (hB : ∀ t < T, MeasurableSet[ℱ t] (B t)) (N : ℝ) (hN : 0 < N)
    (hC : ∀ ω, (∑ t ∈ Finset.range T, if ω ∈ B t then (1:ℝ) else 0) ≤ N) (x : ℝ) (hx : 0 ≤ x) :
    μ.real {ω | x ≤ ∑ t ∈ Finset.range T, if ω ∈ B t then ε t (c t ω) ω else 0} ≤
        Real.exp (-x ^ 2 / (2 * σ ^ 2 * N)) ∧
    μ.real {ω | (∑ t ∈ Finset.range T, if ω ∈ B t then ε t (c t ω) ω else 0) ≤ -x} ≤
        Real.exp (-x ^ 2 / (2 * σ ^ 2 * N)) := by
  have hs : 0 < σ ^ 2 := by positivity
  have hv : -x ^ 2 / (2 * σ ^ 2 * N) = -(x / (σ^2 * N) * x - σ ^ 2 * (x / (σ^2*N)) ^ 2 / 2 * N) := by
    field_simp; ring
  have hq : 0 ≤ σ ^ 2 * (x / (σ^2*N)) ^ 2 / 2 := by positivity
  have hl : 0 ≤ x / (σ^2*N) := by positivity
  constructor
  · rw [hv]
    apply chern μ ℱ ε hε c hc B hB (x / (σ^2*N)) _ _
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    have := hC ω
    have h1 := mul_le_mul_of_nonneg_left hω hl
    have h2 := mul_le_mul_of_nonneg_left this hq
    linarith
  · have hv' : -x ^ 2 / (2 * σ ^ 2 * N) = -((-(x / (σ^2 * N))) * (-x) - σ ^ 2 * (-(x / (σ^2*N))) ^ 2 / 2 * N) := by
      rw [hv]; ring
    rw [hv']
    apply chern μ ℱ ε hε c hc B hB (-(x / (σ^2*N))) _ _
    intro ω hω
    simp only [Set.mem_setOf_eq] at hω
    have := hC ω
    have h1 := mul_le_mul_of_nonneg_left hω hl
    have h2 := mul_le_mul_of_nonneg_left this hq
    have e : σ ^ 2 * (-(x / (σ^2*N))) ^ 2 / 2 = σ ^ 2 * (x / (σ^2*N)) ^ 2 / 2 := by ring
    rw [e]
    nlinarith



open scoped NNReal

lemma sg_mean_zero {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {c : ℝ≥0} (hX : HasSubgaussianMGF X c μ) : ∫ ω, X ω ∂μ = 0 := by
  have h0 : (0:ℝ) ∈ interior (integrableExpSet X μ) := by
    rw [hX.integrableExpSet_eq_univ]; simp
  have hd := hasDerivAt_mgf h0
  simp only [zero_mul, Real.exp_zero, mul_one] at hd
  have hg : HasDerivAt (fun t : ℝ => Real.exp (c * t ^ 2 / 2)) 0 0 := by
    have := ((hasDerivAt_pow 2 (0:ℝ)).const_mul (c:ℝ)).div_const 2 |>.exp
    simpa using this
  have hf := hd.sub hg
  have hmax : IsLocalMax (fun t => mgf X μ t - Real.exp (c * t ^ 2 / 2)) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    simp only [mgf_zero, sub_nonpos]
    simp [hX.mgf_le t]
  have := hmax.hasDerivAt_eq_zero hf
  simpa using this

end M449

lemma pc_succ {K : ℕ} (h : ℕ → Fin K) (m : ℕ) (k : Fin K) :
    pullCount h (m+1) k = pullCount h m k + if h m = k then 1 else 0 := by
  unfold pullCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with hh
  · rw [Finset.card_insert_of_notMem (by simp)]
  · simp

lemma pc_eq_sum {K : ℕ} (h : ℕ → Fin K) (m : ℕ) (k : Fin K) :
    pullCount h m k = ∑ s ∈ Finset.range m, if h s = k then 1 else 0 := by
  unfold pullCount
  rw [Finset.card_filter]

lemma cnt_le {K : ℕ} (h : ℕ → Fin K) (k : Fin K) (n : ℕ) : ∀ m,
    (∑ t ∈ Finset.range m, if h t = k ∧ pullCount h t k < n then (1:ℕ) else 0) ≤
      min (pullCount h m k) n := by
  intro m
  induction m with
  | zero => simp [pullCount]
  | succ m ih =>
    rw [Finset.sum_range_succ, pc_succ]
    by_cases h1 : h m = k
    · by_cases h2 : pullCount h m k < n
      · simp only [h1, h2, and_self, if_true]
        omega
      · simp only [h1, h2, and_false, if_false, if_true]
        omega
    · simp only [h1, false_and, if_false]
      omega

lemma cnt_le_real {K : ℕ} (h : ℕ → Fin K) (k : Fin K) (n T : ℕ) :
    (∑ t ∈ Finset.range T, if h t = k ∧ pullCount h t k < n then (1:ℝ) else 0) ≤ n := by
  have := cnt_le h k n T
  have h2 : (∑ t ∈ Finset.range T, if h t = k ∧ pullCount h t k < n then (1:ℕ) else 0) ≤ n :=
    this.trans (min_le_right _ _)
  have h3 : ((∑ t ∈ Finset.range T, if h t = k ∧ pullCount h t k < n then (1:ℕ) else 0 : ℕ) : ℝ)
      ≤ n := by exact_mod_cast h2
  push_cast at h3
  convert h3 using 2

open M449

open Classical in
lemma armSum_eq {Ω : Type*} {K : ℕ} (T : ℕ) (ε : ℕ → Fin K → Ω → ℝ) (a : ℕ → Ω → Fin K)
    (k : Fin K) (n : ℕ) (ω : Ω) :
    armSum T (ε · · ω) (a · ω) k n = ∑ t ∈ Finset.range T,
      (if ω ∈ {ω | a t ω = k ∧ pullCount (a · ω) t k < n} then ε t (a t ω) ω else 0) := by
  unfold armSum
  refine Finset.sum_congr rfl (fun t _ => ?_)
  simp only [Set.mem_setOf_eq]
  split_ifs with h
  · rw [h.1]
  · rfl

lemma B_meas {Ω : Type*} [mΩ : MeasurableSpace Ω] {K T : ℕ} (ℱ : Filtration ℕ mΩ)
    (a : ℕ → Ω → Fin K) (ha : IsAdaptedActions ℱ T a) (k : Fin K) (n : ℕ) :
    ∀ t < T, MeasurableSet[ℱ t] {ω | a t ω = k ∧ pullCount (a · ω) t k < n} := by
  intro t ht
  have hpc : Measurable[ℱ t] (fun ω => pullCount (a · ω) t k) := by
    have : (fun ω => pullCount (a · ω) t k) =
        fun ω => ∑ s ∈ Finset.range t, if a s ω = k then 1 else 0 := by
      funext ω; exact pc_eq_sum _ _ _
    rw [this]
    refine Finset.measurable_sum _ (fun s hs => ?_)
    have hs' : s < t := Finset.mem_range.mp hs
    have hm : MeasurableSet[ℱ t] (a s ⁻¹' {k}) :=
      ℱ.mono hs'.le _ (ha s (by omega) (measurableSet_singleton k))
    exact Measurable.ite hm measurable_const measurable_const
  have h1 : MeasurableSet[ℱ t] (a t ⁻¹' {k}) := ha t ht (measurableSet_singleton k)
  have h2 : MeasurableSet[ℱ t] ((fun ω => pullCount (a · ω) t k) ⁻¹' Set.Iio n) :=
    hpc measurableSet_Iio
  exact h1.inter h2

open Classical in
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ℱ : Filtration ℕ mΩ) {K T : ℕ} (hK : 2 ≤ K) (hT : 3 ≤ T) (hKT : K ≤ T)
    {σ : ℝ} (hσ : 0 < σ)
    (ε : ℕ → Fin K → Ω → ℝ) (a : ℕ → Ω → Fin K)
    (hε : IsNoiseModel μ ℱ T σ ε) (ha : IsAdaptedActions ℱ T a)
    (k : Fin K) (n : ℕ) (hn : 1 ≤ n) (y : ℝ) (hy : 0 ≤ y) :
    μ.real {ω | n * y ≤ armSum T (ε · · ω) (a · ω) k n} ≤ Real.exp (-(n * y ^ 2) / (2 * σ ^ 2)) ∧
      μ.real {ω | armSum T (ε · · ω) (a · ω) k n ≤ -(n * y)} ≤
        Real.exp (-(n * y ^ 2) / (2 * σ ^ 2)) := by
  have hnpos : (0:ℝ) < n := by exact_mod_cast hn
  have key := tails μ ℱ hσ ε hε a ha (fun t => {ω | a t ω = k ∧ pullCount (a · ω) t k < n})
    (B_meas ℱ a ha k n) (n : ℝ) hnpos (fun ω => by
      have := cnt_le_real (a · ω) k n T
      simpa only [Set.mem_setOf_eq] using this) ((n:ℝ) * y) (by positivity)
  have hexp : -((n:ℝ) * y) ^ 2 / (2 * σ ^ 2 * n) = -(n * y ^ 2) / (2 * σ ^ 2) := by
    field_simp
  rw [hexp] at key
  simp_rw [armSum_eq]
  convert key
