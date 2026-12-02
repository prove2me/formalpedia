-- Prove2me | solution 1 for PowerOfDUniversality.Diffusion.proposition_5_1_claim_iii
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T08:41:29.536184+00:00
-- url     : https://prove2.me/submissions/b26a072d-0c5f-4bce-a59c-19f49882defa

import Mathlib
import Definitions.hex_3d.hex_50.Def_PowerOfDUniversality_Diffusion_Schemes
import Theorems.hex_11.hex_a3.Thm_PowerOfDUniversality_Diffusion_proposition_3_5_rule
import Theorems.hex_22.hex_bd.Thm_PowerOfDUniversality_Diffusion_clock_expected_count
import Theorems.hex_8a.hex_0e.Thm_PowerOfDUniversality_Diffusion_proposition_3_6_miss_prob

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Diffusion.Claim3Aux

open PowerOfDUniversality.Diffusion BellWilliams2001.ThresholdPolicy

lemma stateAfter_eq (b : ℕ∞) (N : ℕ) (Q₀ : ℕ → ℕ) (M : ℕ → Mark) (k : ℕ) :
    stateAfter b N Q₀ M k = stateAfterRule b N jsqdPosition Q₀ M k := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [stateAfter, stateAfterRule, ih]; rfl

lemma l1dist_diffScaled (N : ℕ) (Q Q' : ℕ → ℕ) (h0 : Q 0 = Q' 0) :
    PowerOfDUniversality.Fluid.l1dist (diffScaled N Q) (diffScaled N Q') =
      ENNReal.ofReal (1 / Real.sqrt N) *
        PowerOfDUniversality.Fluid.l1dist (fun i => (Q i : ℝ)) (fun i => (Q' i : ℝ)) := by
  unfold PowerOfDUniversality.Fluid.l1dist
  rw [← ENNReal.tsum_mul_left]
  congr 1
  funext i
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold diffScaled
  rcases Nat.lt_trichotomy i 1 with hi | hi | hi
  · have : i = 0 := by omega
    subst this; simp [h0]
  · subst hi
    simp only [one_ne_zero, if_false, if_true]
    rw [show -(((N : ℝ) - Q 1) / Real.sqrt N) - -(((N : ℝ) - Q' 1) / Real.sqrt N) =
      ((Q 1 : ℝ) - Q' 1) * (1 / Real.sqrt N) by ring, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt N)]
    ring
  · have h0' : i ≠ 0 := by omega
    have h1' : i ≠ 1 := by omega
    simp only [h0', h1', if_false]
    rw [show (Q i : ℝ) / Real.sqrt N - (Q' i : ℝ) / Real.sqrt N =
      ((Q i : ℝ) - Q' i) * (1 / Real.sqrt N) by ring, abs_mul,
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt N)]
    ring

lemma partialSum_mono (E : ℕ → ℝ) (hE : ∀ r, 1 ≤ r → 0 ≤ E r) {a b : ℕ} (hab : a ≤ b) :
    partialSum E a ≤ partialSum E b := by
  unfold partialSum
  apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hab)
  intro i hi _
  exact hE i (Finset.mem_Icc.mp hi).1

lemma partialSum_le_of_le_count (E : ℕ → ℝ) (hE : ∀ r, 1 ≤ r → 0 ≤ E r) (s : ℝ) (r : ℕ)
    (hr1 : 1 ≤ r) (hr : r ≤ (renewalCount (partialSum E) s).toNat) :
    partialSum E r ≤ s := by
  set R := renewalCount (partialSum E) s with hR
  have hRtop : R ≠ ⊤ := by
    intro h; rw [h] at hr; simp at hr; omega
  have hle : (r : ℕ∞) ≤ R := by
    rw [← ENat.coe_toNat hRtop]; exact_mod_cast hr
  have hlt : ((r - 1 : ℕ) : ℕ∞) < R := lt_of_lt_of_le (by exact_mod_cast (by omega : r - 1 < r)) hle
  rw [hR] at hlt
  unfold renewalCount at hlt
  obtain ⟨n, hn⟩ := lt_iSup_iff.mp hlt
  obtain ⟨hSn, hn'⟩ := lt_iSup_iff.mp hn
  have : r ≤ n := by have := (show ((r - 1 : ℕ) : ℕ∞) < n from hn'); norm_cast at this; omega
  exact (partialSum_mono E hE this).trans hSn

/-- A mark in the support of the mark law. -/
def ValidMark (N : ℕ) (m : Mark) : Prop :=
  (m.arrival = true → m.sample ⊆ Finset.Icc 1 N ∧ m.sample.Nonempty) ∧
  (m.arrival = false → 1 ≤ m.pos ∧ m.pos ≤ N)

/-- The marks at which JSQ(d) and JSQ(n, d) differ. -/
def badSet (n : ℕ) : Set Mark := {m | m.arrival = true ∧ n + 1 < jsqdPosition m}

/-- The set of primitive pairs for which event `r + 1` falls in `[0, t]` and is a differing arrival. -/
def evSet (n : ℕ) (t : ℝ) (r : ℕ) : Set ((ℕ → ℝ) × (ℕ → Mark)) :=
  {x | partialSum x.1 (r + 1) ≤ t ∧ x.2 (r + 1) ∈ badSet n}

/-- The number of differing arrivals in `[0, t]` (in `[0, ∞]`). -/
noncomputable def Dsum (n : ℕ) (t : ℝ) (x : (ℕ → ℝ) × (ℕ → Mark)) : ℝ≥0∞ :=
  ∑' r : ℕ, (evSet n t r).indicator 1 x

lemma jsqd_mem (N : ℕ) (m : Mark) (hm : ValidMark N m) (ha : m.arrival = true) :
    1 ≤ jsqdPosition m ∧ jsqdPosition m ≤ N := by
  obtain ⟨hsub, hne⟩ := hm.1 ha
  have hmem : jsqdPosition m ∈ m.sample := by
    unfold jsqdPosition
    have := Nat.sInf_mem (s := (m.sample : Set ℕ)) (by exact_mod_cast hne)
    exact_mod_cast this
  exact Finset.mem_Icc.mp (hsub hmem)

lemma stateAfterRule_zero (b : ℕ∞) (N : ℕ) (pos : Mark → ℕ) (Q₀ : ℕ → ℕ) (M : ℕ → Mark)
    (k : ℕ) : stateAfterRule b N pos Q₀ M k 0 = Q₀ 0 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [stateAfterRule, stepRule]
    split_ifs
    · unfold arrive; split_ifs
      · rw [Function.update_of_ne (by omega)]; exact ih
      · exact ih
    · unfold depart; split_ifs with h
      · rw [Function.update_of_ne (by omega)]; exact ih
      · exact ih

lemma card_le_Dsum (n : ℕ) (E : ℕ → ℝ) (hE : ∀ r, 1 ≤ r → 0 ≤ E r) (M : ℕ → Mark)
    (t s : ℝ) (hst : s ≤ t) :
    ((((Finset.Icc 1 (renewalCount (partialSum E) s).toNat).filter
      (fun r => (M r).arrival = true ∧ jsqdPosition (M r) ≠ jsqndPosition n (M r))).card : ℕ) :
        ℝ≥0∞) ≤ Dsum n t (E, M) := by
  set K := (renewalCount (partialSum E) s).toNat with hK
  rw [Finset.card_filter, Nat.cast_sum]
  have hIcc : Finset.Icc 1 K = (Finset.range K).map ⟨(· + 1), add_left_injective 1⟩ := by
    ext r; simp only [Finset.mem_Icc, Finset.mem_map, Finset.mem_range,
      Function.Embedding.coeFn_mk]
    constructor
    · intro h; exact ⟨r - 1, by omega, by omega⟩
    · rintro ⟨a, ha, rfl⟩; omega
  rw [hIcc, Finset.sum_map]
  unfold Dsum
  refine le_trans ?_ (ENNReal.sum_le_tsum (Finset.range K))
  apply Finset.sum_le_sum
  intro r hr
  simp only [Function.Embedding.coeFn_mk]
  split_ifs with h
  · rw [Set.indicator_of_mem]
    · simp
    refine ⟨?_, h.1, ?_⟩
    · have := partialSum_le_of_le_count E hE s (r + 1) (by omega)
        (by rw [Finset.mem_range] at hr; omega)
      show partialSum E (r + 1) ≤ t
      linarith
    · show n + 1 < jsqdPosition (M (r + 1))
      by_contra hc
      push Not at hc
      apply h.2
      unfold jsqndPosition
      rw [if_pos hc]
  · simp

lemma pathwise (b : ℕ∞) (N n : ℕ) (Q₀ : ℕ → ℕ) (hQ₀ : IsOccupancy N b Q₀) (E : ℕ → ℝ)
    (hE : ∀ r, 1 ≤ r → 0 ≤ E r) (M : ℕ → Mark) (hM : ∀ r, 1 ≤ r → ValidMark N (M r))
    (t s : ℝ) (hst : s ≤ t) :
    PowerOfDUniversality.Fluid.l1dist (diffusionProcess b N Q₀ E M s)
        (diffusionProcessRule b N (jsqndPosition n) Q₀ E M s) ≤
      ENNReal.ofReal (1 / Real.sqrt N) * (2 * Dsum n t (E, M)) := by
  set K := (renewalCount (partialSum E) s).toNat with hK
  have h1 : diffusionProcess b N Q₀ E M s =
      diffScaled N (stateAfterRule b N jsqdPosition Q₀ M K) := by
    simp only [diffusionProcess, occupancyProcess, stateAfter_eq, hK]
  have h2 : diffusionProcessRule b N (jsqndPosition n) Q₀ E M s =
      diffScaled N (stateAfterRule b N (jsqndPosition n) Q₀ M K) := by
    simp only [diffusionProcessRule, occupancyProcessRule, hK]
  -- validity for Proposition 3.5
  have hval : ∀ r, 1 ≤ r → r ≤ K →
      ((M r).arrival = true → 1 ≤ jsqdPosition (M r) ∧ jsqdPosition (M r) ≤ N ∧
        1 ≤ jsqndPosition n (M r) ∧ jsqndPosition n (M r) ≤ N) ∧
      ((M r).arrival = false → 1 ≤ (M r).pos ∧ (M r).pos ≤ N) := by
    intro r hr1 _
    refine ⟨fun ha => ?_, (hM r hr1).2⟩
    obtain ⟨p1, p2⟩ := jsqd_mem N (M r) (hM r hr1) ha
    refine ⟨p1, p2, ?_, ?_⟩ <;> unfold jsqndPosition <;> split_ifs <;> omega
  have key := proposition_3_5_rule N b jsqdPosition (jsqndPosition n) Q₀ hQ₀ M K hval
  rw [h1, h2, l1dist_diffScaled N _ _ (by rw [stateAfterRule_zero, stateAfterRule_zero])]
  gcongr
  refine key.trans ?_
  gcongr
  exact card_le_Dsum n E hE M t s hst

lemma markLaw_prob (N d : ℕ) (lam : ℝ) (hN : 1 ≤ N) (hdN : d ≤ N) (hlam : 0 ≤ lam) :
    IsProbabilityMeasure (markLaw N d lam) := by
  constructor
  unfold markLaw
  rw [Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.coe_finsetSum,
    Finset.sum_apply]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one, Finset.sum_const,
    Finset.card_powersetCard, Nat.card_Icc, add_tsub_cancel_right, nsmul_eq_mul]
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hc : (0 : ℝ) < N.choose d := by exact_mod_cast Nat.choose_pos hdN
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast N,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  rw [show ((N.choose d : ℕ) : ℝ) * (lam / (lam + N) / (N.choose d)) + (N : ℝ) * (1 / (lam + N)) = 1
    by field_simp]
  simp

lemma expMeasure_Iio (ρ : ℝ) : ProbabilityTheory.expMeasure ρ (Set.Iio 0) = 0 := by
  unfold ProbabilityTheory.expMeasure ProbabilityTheory.gammaMeasure
  rw [withDensity_apply _ measurableSet_Iio]
  exact ProbabilityTheory.lintegral_exponentialPDF_of_nonpos le_rfl

lemma markLaw_invalid (N d : ℕ) (lam : ℝ) (hd1 : 1 ≤ d) :
    markLaw N d lam {m | ¬ ValidMark N m} = 0 := by
  have hmeas : MeasurableSet {m : Mark | ¬ ValidMark N m} := MeasurableSpace.measurableSet_top
  unfold markLaw
  rw [Measure.add_apply, Measure.coe_finsetSum, Finset.sum_apply, Measure.coe_finsetSum,
    Finset.sum_apply]
  rw [add_eq_zero]
  constructor
  · apply Finset.sum_eq_zero
    intro S hS
    rw [Measure.smul_apply, Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem]
    · simp
    simp only [Set.mem_setOf_eq, not_not]
    rw [Finset.mem_powersetCard] at hS
    refine ⟨fun _ => ⟨hS.1, ?_⟩, fun h => absurd h (by simp)⟩
    rw [← Finset.card_pos, hS.2]; omega
  · apply Finset.sum_eq_zero
    intro k hk
    rw [Measure.smul_apply, Measure.dirac_apply' _ hmeas, Set.indicator_of_notMem]
    · simp
    simp only [Set.mem_setOf_eq, not_not]
    rw [Finset.mem_Icc] at hk
    exact ⟨fun h => absurd h (by simp), fun _ => hk⟩

section Sys

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {N d : ℕ} {lam : ℝ} {b : ℕ∞}
  {Q₀ : Ω → ℕ → ℕ} {E : Ω → ℕ → ℝ} {M : Ω → ℕ → Mark}

lemma sys_probs (h : IsJSQdSystem P N d lam b Q₀ E M) :
    IsProbabilityMeasure (ProbabilityTheory.expMeasure (lam + N)) ∧
      IsProbabilityMeasure (markLaw N d lam) := by
  have hN : 1 ≤ N := h.one_le_d.trans h.d_le_N
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  exact ⟨ProbabilityTheory.isProbabilityMeasure_expMeasure (by linarith [h.lam_nonneg]),
    markLaw_prob N d lam hN h.d_le_N h.lam_nonneg⟩

lemma law_EM (h : IsJSQdSystem P N d lam b Q₀ E M) :
    P.map (fun ω => (E ω, M ω)) =
      (Measure.infinitePi fun _ : ℕ => ProbabilityTheory.expMeasure (lam + N)).prod
        (Measure.infinitePi fun _ : ℕ => markLaw N d lam) := by
  obtain ⟨h1, h2⟩ := sys_probs h
  have := h.isProb
  have hm : Measurable (fun ω => (Q₀ ω, E ω, M ω)) :=
    h.meas_init.prodMk (h.meas_clock.prodMk h.meas_marks)
  have : (fun ω => (E ω, M ω)) = Prod.snd ∘ (fun ω => (Q₀ ω, E ω, M ω)) := rfl
  rw [this, ← Measure.map_map measurable_snd hm, h.law, Measure.map_snd_prod]
  have : (P.map Q₀) Set.univ = 1 := by
    rw [Measure.map_apply h.meas_init MeasurableSet.univ, Set.preimage_univ, measure_univ]
  rw [this, one_smul]

lemma ae_E_nonneg (h : IsJSQdSystem P N d lam b Q₀ E M) :
    ∀ᵐ ω ∂P, ∀ r, 1 ≤ r → 0 ≤ E ω r := by
  obtain ⟨h1, h2⟩ := sys_probs h
  have hlaw := law_EM h
  rw [ae_all_iff]
  intro r
  have hm : Measurable (fun ω => (E ω, M ω)) := h.meas_clock.prodMk h.meas_marks
  have hset : MeasurableSet {x : (ℕ → ℝ) × (ℕ → Mark) | x.1 r < 0} :=
    measurableSet_lt (by fun_prop) measurable_const
  have : P {ω | E ω r < 0} = 0 := by
    have e1 : {ω | E ω r < 0} = (fun ω => (E ω, M ω)) ⁻¹' {x | x.1 r < 0} := rfl
    rw [e1, ← Measure.map_apply hm hset, hlaw]
    have e2 : {x : (ℕ → ℝ) × (ℕ → Mark) | x.1 r < 0} = {e : ℕ → ℝ | e r < 0} ×ˢ Set.univ := by
      ext x; simp
    rw [e2, Measure.prod_prod]
    have : (Measure.infinitePi fun _ : ℕ => ProbabilityTheory.expMeasure (lam + N))
        {e : ℕ → ℝ | e r < 0} = 0 := by
      have e3 : {e : ℕ → ℝ | e r < 0} = (fun e => e r) ⁻¹' Set.Iio 0 := rfl
      rw [e3, ← Measure.map_apply (measurable_pi_apply r) measurableSet_Iio,
        Measure.infinitePi_map_eval, expMeasure_Iio]
    rw [this, zero_mul]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with ω hω
  intro _
  simpa using hω

lemma ae_valid (h : IsJSQdSystem P N d lam b Q₀ E M) :
    ∀ᵐ ω ∂P, ∀ r, ValidMark N (M ω r) := by
  obtain ⟨h1, h2⟩ := sys_probs h
  have hlaw := law_EM h
  rw [ae_all_iff]
  intro r
  have hm : Measurable (fun ω => (E ω, M ω)) := h.meas_clock.prodMk h.meas_marks
  have hmeasf : Measurable (fun x : (ℕ → ℝ) × (ℕ → Mark) => x.2 r) :=
    (measurable_pi_apply r).comp measurable_snd
  have hset : MeasurableSet {x : (ℕ → ℝ) × (ℕ → Mark) | ¬ ValidMark N (x.2 r)} :=
    hmeasf (MeasurableSpace.measurableSet_top (s := {m : Mark | ¬ ValidMark N m}))
  have : P {ω | ¬ ValidMark N (M ω r)} = 0 := by
    have e1 : {ω | ¬ ValidMark N (M ω r)} =
        (fun ω => (E ω, M ω)) ⁻¹' {x | ¬ ValidMark N (x.2 r)} := rfl
    rw [e1, ← Measure.map_apply hm hset, hlaw]
    have e2 : {x : (ℕ → ℝ) × (ℕ → Mark) | ¬ ValidMark N (x.2 r)} =
        Set.univ ×ˢ {m : ℕ → Mark | ¬ ValidMark N (m r)} := by
      ext x; simp
    rw [e2, Measure.prod_prod]
    have : (Measure.infinitePi fun _ : ℕ => markLaw N d lam)
        {m : ℕ → Mark | ¬ ValidMark N (m r)} = 0 := by
      have e3 : {m : ℕ → Mark | ¬ ValidMark N (m r)} =
          (fun m => m r) ⁻¹' {m | ¬ ValidMark N m} := rfl
      rw [e3, ← Measure.map_apply (measurable_pi_apply r) MeasurableSpace.measurableSet_top,
        Measure.infinitePi_map_eval, markLaw_invalid N d lam h.one_le_d]
    rw [this, mul_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp this] with ω hω
  simpa using hω

lemma measurableSet_evSet (n : ℕ) (t : ℝ) (r : ℕ) : MeasurableSet (evSet n t r) := by
  have h1 : MeasurableSet {x : (ℕ → ℝ) × (ℕ → Mark) | partialSum x.1 (r + 1) ≤ t} := by
    unfold partialSum
    exact measurableSet_le (by fun_prop) measurable_const
  have hmeasf : Measurable (fun x : (ℕ → ℝ) × (ℕ → Mark) => x.2 (r + 1)) :=
    (measurable_pi_apply (r + 1)).comp measurable_snd
  have h2 : MeasurableSet {x : (ℕ → ℝ) × (ℕ → Mark) | x.2 (r + 1) ∈ badSet n} :=
    hmeasf (MeasurableSpace.measurableSet_top (s := badSet n))
  exact h1.inter h2

lemma measurable_Dsum (n : ℕ) (t : ℝ) : Measurable (Dsum n t) := by
  unfold Dsum
  exact Measurable.ennreal_tsum fun r => measurable_one.indicator (measurableSet_evSet n t r)

lemma lintegral_Dsum (h : IsJSQdSystem P N d lam b Q₀ E M) (n : ℕ) (t : ℝ) :
    ∫⁻ ω, Dsum n t (E ω, M ω) ∂P =
      (∑' r : ℕ, (Measure.infinitePi fun _ : ℕ => ProbabilityTheory.expMeasure (lam + N))
        {e | partialSum e (r + 1) ≤ t}) * markLaw N d lam (badSet n) := by
  obtain ⟨h1, h2⟩ := sys_probs h
  have hm : Measurable (fun ω => (E ω, M ω)) := h.meas_clock.prodMk h.meas_marks
  rw [← lintegral_map (measurable_Dsum n t) hm, law_EM h]
  unfold Dsum
  rw [lintegral_tsum (fun r => (measurable_one.indicator (measurableSet_evSet n t r)).aemeasurable),
    ← ENNReal.tsum_mul_right]
  congr 1
  funext r
  rw [lintegral_indicator_one (measurableSet_evSet n t r)]
  have e2 : evSet n t r = {e : ℕ → ℝ | partialSum e (r + 1) ≤ t} ×ˢ
      {m : ℕ → Mark | m (r + 1) ∈ badSet n} := by
    ext x; simp [evSet]
  rw [e2, Measure.prod_prod]
  congr 1
  have e3 : {m : ℕ → Mark | m (r + 1) ∈ badSet n} = (fun m => m (r + 1)) ⁻¹' badSet n := rfl
  rw [e3, ← Measure.map_apply (measurable_pi_apply (r + 1)) MeasurableSpace.measurableSet_top,
    Measure.infinitePi_map_eval]

lemma markLaw_bad_le (h : IsJSQdSystem P N d lam b Q₀ E M) (n : ℕ) :
    markLaw N d lam (badSet n) ≤ ENNReal.ofReal (lam / (lam + N) *
      (if n ≤ N then (1 - (n : ℝ) / N) ^ d else 0)) := by
  split_ifs with hn
  · exact proposition_3_6_miss_prob N d n lam h.lam_nonneg h.one_le_d h.d_le_N hn
  · refine le_trans (measure_mono ?_) (le_of_eq (markLaw_invalid N d lam h.one_le_d)) |>.trans bot_le
    intro m hm hv
    obtain ⟨ha, hlt⟩ := hm
    have := jsqd_mem N m hv ha
    omega

end Sys

end PowerOfDUniversality.Diffusion.Claim3Aux

open PowerOfDUniversality.Diffusion PowerOfDUniversality.Diffusion.Claim3Aux
  BellWilliams2001.ThresholdPolicy

theorem solution (b : ℕ∞) (d : ℕ → ℕ) (lam : ℕ → ℝ) {Ω : ℕ → Type}
    [∀ N, MeasurableSpace (Ω N)] (P : ∀ N, Measure (Ω N)) (Q₀ : ∀ N, Ω N → ℕ → ℕ)
    (E : ∀ N, Ω N → ℕ → ℝ) (M : ∀ N, Ω N → ℕ → Mark) (n : ℕ → ℕ)
    (hsys : ∀ᶠ N in atTop, IsJSQdSystem (P N) N (d N) (lam N) b (Q₀ N) (E N) (M N))
    (hlam : ∀ᶠ N in atTop, lam N ≤ N)
    (hn : Tendsto (fun N : ℕ => Real.sqrt N * (1 - (n N : ℝ) / N) ^ d N) atTop (𝓝 0)) :
    CloseInProb P (fun N ω => diffusionProcess b N (Q₀ N ω) (E N ω) (M N ω))
      (fun N ω => diffusionProcessRule b N (jsqndPosition (n N)) (Q₀ N ω) (E N ω) (M N ω)) := by
  intro t ht ε hε
  set G : ℕ → ℝ := fun N => if n N ≤ N then (1 - (n N : ℝ) / N) ^ d N else 0 with hGdef
  have hG0 : ∀ N, 0 ≤ G N := by
    intro N
    simp only [hGdef]
    split_ifs with h
    · apply pow_nonneg
      rcases Nat.eq_zero_or_pos N with hN | hN
      · subst hN; simp
      · have : (n N : ℝ) / N ≤ 1 := by
          rw [div_le_one (by exact_mod_cast hN)]; exact_mod_cast h
        linarith
    · exact le_rfl
  have hG : Tendsto (fun N : ℕ => Real.sqrt N * G N) atTop (𝓝 0) := by
    have hn' : Tendsto (fun N : ℕ => ‖Real.sqrt N * (1 - (n N : ℝ) / N) ^ d N‖) atTop (𝓝 0) := by
      simpa using hn.norm
    refine squeeze_zero_norm' (Eventually.of_forall fun N => ?_) hn'
    simp only [hGdef]
    split_ifs
    · exact le_rfl
    · simp only [mul_zero, norm_zero]; exact norm_nonneg _
  set C : ℝ := 2 * Real.exp 1 * (t + 1) / ε with hC
  have hlim : Tendsto (fun N : ℕ => ENNReal.ofReal (C * (Real.sqrt N * G N))) atTop (𝓝 0) := by
    have := ENNReal.tendsto_ofReal (hG.const_mul C)
    simpa using this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    (Eventually.of_forall fun _ => bot_le) ?_
  filter_upwards [hsys, hlam] with N hS hl
  have hN : 1 ≤ N := hS.one_le_d.trans hS.d_le_N
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hsN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hNr
  have hρ : 0 < lam N + N := by linarith [hS.lam_nonneg]
  have := hS.isProb
  obtain ⟨f, hf⟩ : ∃ f : Ω N → ℝ≥0∞, f = fun ω =>
      ENNReal.ofReal (1 / Real.sqrt N) * (2 * Dsum (n N) t (E N ω, M N ω)) := ⟨_, rfl⟩
  have hfm : Measurable f := by
    rw [hf]
    have hm : Measurable (fun ω => (E N ω, M N ω)) := hS.meas_clock.prodMk hS.meas_marks
    exact measurable_const.mul (measurable_const.mul ((measurable_Dsum (n N) t).comp hm))
  -- Step 1: pathwise domination on a full-measure set
  have step1 : P N {ω | ENNReal.ofReal ε ≤ PowerOfDUniversality.Fluid.supDistL1
      (diffusionProcess b N (Q₀ N ω) (E N ω) (M N ω))
      (diffusionProcessRule b N (jsqndPosition (n N)) (Q₀ N ω) (E N ω) (M N ω)) t} ≤
      P N {ω | ENNReal.ofReal ε ≤ f ω} := by
    apply measure_mono_ae
    filter_upwards [ae_E_nonneg hS, ae_valid hS] with ω hE hM
    intro hω
    change ENNReal.ofReal ε ≤ _ at hω
    change ENNReal.ofReal ε ≤ f ω
    refine hω.trans ?_
    rw [hf]
    unfold PowerOfDUniversality.Fluid.supDistL1
    refine iSup₂_le fun s hs => ?_
    exact pathwise b N (n N) (Q₀ N ω) (hS.init_occ ω) (E N ω) hE (M N ω)
      (fun r _ => hM r) t s hs.2
  -- Step 2: Markov
  have step2 := meas_ge_le_lintegral_div (μ := P N) hfm.aemeasurable
    (ENNReal.ofReal_pos.mpr hε).ne' ENNReal.ofReal_ne_top
  -- Step 3: the expectation
  have step3 : ∫⁻ ω, f ω ∂P N ≤ ENNReal.ofReal (1 / Real.sqrt N) * (2 *
      (ENNReal.ofReal (Real.exp 1 * (lam N + N) * (t + 1)) *
        ENNReal.ofReal (lam N / (lam N + N) * G N))) := by
    have hDm : Measurable (fun ω => Dsum (n N) t (E N ω, M N ω)) :=
      (measurable_Dsum (n N) t).comp (hS.meas_clock.prodMk hS.meas_marks)
    rw [hf]
    show ∫⁻ ω, ENNReal.ofReal (1 / Real.sqrt N) * (2 * Dsum (n N) t (E N ω, M N ω)) ∂P N ≤ _
    rw [lintegral_const_mul _ (hDm.const_mul 2), lintegral_const_mul _ hDm, lintegral_Dsum hS]
    gcongr
    · exact clock_expected_count (lam N + N) hρ t ht
    · exact markLaw_bad_le hS (n N)
  refine step1.trans (step2.trans ((ENNReal.div_le_div_right step3 _).trans ?_))
  have hGN := hG0 N
  have hR : ENNReal.ofReal (1 / Real.sqrt N) * (2 *
      (ENNReal.ofReal (Real.exp 1 * (lam N + N) * (t + 1)) *
        ENNReal.ofReal (lam N / (lam N + N) * G N))) / ENNReal.ofReal ε =
      ENNReal.ofReal ((1 / Real.sqrt N) * (2 * (Real.exp 1 * (lam N + N) * (t + 1) *
        (lam N / (lam N + N) * G N))) / ε) := by
    have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
    have hl0 := hS.lam_nonneg
    rw [h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_div_of_pos hε]
  rw [hR]
  apply ENNReal.ofReal_le_ofReal
  rw [hC]
  have hsq : Real.sqrt N * Real.sqrt N = N := Real.mul_self_sqrt hNr.le
  rw [div_le_iff₀ hε]
  have key : 1 / Real.sqrt N * (2 * (Real.exp 1 * (lam N + N) * (t + 1) *
      (lam N / (lam N + N) * G N))) =
      2 * Real.exp 1 * (t + 1) * G N * (lam N / Real.sqrt N) := by
    field_simp
  rw [key]
  have hl' : lam N / Real.sqrt N ≤ Real.sqrt N := by
    rw [div_le_iff₀ hsN, hsq]; exact hl
  have : 0 ≤ 2 * Real.exp 1 * (t + 1) * G N := by positivity
  calc 2 * Real.exp 1 * (t + 1) * G N * (lam N / Real.sqrt N)
      ≤ 2 * Real.exp 1 * (t + 1) * G N * Real.sqrt N := mul_le_mul_of_nonneg_left hl' this
    _ = 2 * Real.exp 1 * (t + 1) / ε * (Real.sqrt N * G N) * ε := by field_simp
