-- Prove2me | solution 1 for PowerOfDUniversality.Fluid.fluid_cadlag_ae
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T14:41:17.276485+00:00
-- url     : https://prove2.me/submissions/26c1260c-13c9-45f0-8a8e-a863d83f458b

import Mathlib
import Definitions.hex_57.hex_23.Def_PowerOfDUniversality_Fluid_Model
import Definitions.hex_93.hex_bb.Def_PowerOfDUniversality_Fluid_FluidSpace

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace PowerOfDUniversality.Fluid.CadAux

open PowerOfDUniversality.Fluid

lemma renewalCount_toNat' (X : ℕ → ℝ) (t : ℝ) :
    (BellWilliams2001.ThresholdPolicy.renewalCount X t).toNat = sSup {n | X n ≤ t} := by
  unfold BellWilliams2001.ThresholdPolicy.renewalCount
  by_cases hb : BddAbove {n | X n ≤ t}
  · have key : (⨆ (n : ℕ) (_ : X n ≤ t), (n : ℕ∞)) = ((sSup {n | X n ≤ t} : ℕ) : ℕ∞) := by
      apply le_antisymm
      · apply iSup₂_le
        intro n hn
        exact_mod_cast le_csSup hb hn
      · rcases Set.eq_empty_or_nonempty {n | X n ≤ t} with he | hne
        · rw [he, csSup_empty]; simp
        · exact le_iSup₂_of_le (sSup {n | X n ≤ t}) (Nat.sSup_mem hne hb) le_rfl
    rw [key, ENat.toNat_natCast]
  · rw [csSup_of_not_bddAbove hb, csSup_empty]
    have : (⨆ (n : ℕ) (_ : X n ≤ t), (n : ℕ∞)) = ⊤ := by
      rw [ENat.eq_top_iff_forall_ge]
      intro m
      have : ¬ ∀ n, X n ≤ t → n ≤ m := fun h => hb ⟨m, h⟩
      push Not at this
      obtain ⟨n, hn, hmn⟩ := this
      exact le_iSup₂_of_le n hn (by exact_mod_cast hmn.le)
    rw [this]; rfl

lemma l1dist_self' (x : ℕ → ℝ) : l1dist x x = 0 := by
  simp [l1dist]

lemma count_right {X : ℕ → ℝ} (hX : Tendsto X atTop atTop) (t : ℝ) :
    ∀ᶠ s in 𝓝[≥] t, {n | X n ≤ s} = {n | X n ≤ t} := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hX.eventually_gt_atTop (t + 1))
  have h1 : ∀ᶠ s in 𝓝[≥] t, s < t + 1 :=
    nhdsWithin_le_nhds (eventually_lt_nhds (by linarith))
  have h2 : ∀ᶠ s in 𝓝[≥] t, ∀ n ∈ Finset.range M, (X n ≤ s ↔ X n ≤ t) := by
    rw [Filter.eventually_all_finset]
    intro n _
    by_cases hn : X n ≤ t
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact ⟨fun _ => hn, fun _ => hn.trans hs⟩
    · push Not at hn
      filter_upwards [nhdsWithin_le_nhds (eventually_lt_nhds hn)] with s hs
      exact ⟨fun h => absurd (h.trans_lt hs) (lt_irrefl _), fun h => absurd h (not_le.mpr hn)⟩
  filter_upwards [h1, h2, self_mem_nhdsWithin] with s hs1 hs2 hs3
  have hs3' : t ≤ s := hs3
  ext n
  simp only [mem_setOf_eq]
  by_cases hnM : n < M
  · exact hs2 n (Finset.mem_range.mpr hnM)
  · have := hM n (not_lt.mp hnM)
    constructor <;> intro h <;> linarith

lemma count_left {X : ℕ → ℝ} (hX : Tendsto X atTop atTop) (t : ℝ) :
    ∀ᶠ s in 𝓝[<] t, {n | X n ≤ s} = {n | X n < t} := by
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hX.eventually_gt_atTop t)
  have h2 : ∀ᶠ s in 𝓝[<] t, ∀ n ∈ Finset.range M, (X n ≤ s ↔ X n < t) := by
    rw [Filter.eventually_all_finset]
    intro n _
    by_cases hn : X n < t
    · filter_upwards [nhdsWithin_le_nhds (eventually_gt_nhds hn)] with s hs
      exact ⟨fun _ => hn, fun _ => hs.le⟩
    · push Not at hn
      filter_upwards [self_mem_nhdsWithin] with s hs
      have hs' : s < t := hs
      exact ⟨fun h => absurd (h.trans_lt hs') (not_lt.mpr hn), fun h => absurd h (not_lt.mpr hn)⟩
  filter_upwards [h2, self_mem_nhdsWithin] with s hs2 hs3
  have hs3' : s < t := hs3
  ext n
  simp only [mem_setOf_eq]
  by_cases hnM : n < M
  · exact hs2 n (Finset.mem_range.mpr hnM)
  · have := hM n (not_lt.mp hnM)
    constructor <;> intro h <;> linarith

/-- A path that is a function of the counting process of a sequence tending to `+∞` is càdlàg. -/
lemma isCadlagL1_of_count {X : ℕ → ℝ} (hX : Tendsto X atTop atTop) (g : ℕ → ℕ → ℝ) :
    IsCadlagL1 (fun t => g (sSup {n | X n ≤ t})) := by
  refine ⟨fun t _ => ?_, fun t _ => ⟨g (sSup {n | X n < t}), ?_⟩⟩
  · apply tendsto_const_nhds.congr'
    filter_upwards [count_right hX t] with s hs
    rw [hs, l1dist_self']
  · apply tendsto_const_nhds.congr'
    filter_upwards [count_left hX t] with s hs
    rw [hs, l1dist_self']

lemma partialSum_mono {x : ℕ → ℝ} (h0 : ∀ j, 0 ≤ x j) :
    Monotone (BellWilliams2001.ThresholdPolicy.partialSum x) := by
  intro m n hmn
  unfold BellWilliams2001.ThresholdPolicy.partialSum
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc le_rfl hmn)
    (fun i _ _ => h0 i)

lemma tendsto_partialSum {x : ℕ → ℝ} (h0 : ∀ j, 0 ≤ x j) (hf : ∃ᶠ j in atTop, 1 ≤ x (j + 1)) :
    Tendsto (BellWilliams2001.ThresholdPolicy.partialSum x) atTop atTop := by
  have hK : ∀ K : ℕ, ∃ n, (K : ℝ) ≤ BellWilliams2001.ThresholdPolicy.partialSum x n := by
    intro K
    induction K with
    | zero => exact ⟨0, by simp [BellWilliams2001.ThresholdPolicy.partialSum]⟩
    | succ K ih =>
      obtain ⟨n, hn⟩ := ih
      obtain ⟨j, hjn, hj⟩ := Filter.frequently_atTop.mp hf n
      refine ⟨j + 1, ?_⟩
      have hsub : insert (j + 1) (Finset.Icc 1 n) ⊆ Finset.Icc 1 (j + 1) := by
        intro i hi
        rcases Finset.mem_insert.mp hi with h | h
        · subst h; simp
        · simp only [Finset.mem_Icc] at h ⊢; omega
      have hnot : j + 1 ∉ Finset.Icc 1 n := by simp; omega
      have := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => h0 i)
      rw [Finset.sum_insert hnot] at this
      unfold BellWilliams2001.ThresholdPolicy.partialSum at hn ⊢
      push_cast
      linarith
  refine (partialSum_mono h0).tendsto_atTop_atTop fun B => ?_
  obtain ⟨n, hn⟩ := hK ⌈B⌉₊
  exact ⟨n, (Nat.le_ceil B).trans hn⟩

lemma expMeasure_Iio_zero (r : ℝ) : expMeasure r (Iio 0) = 0 := by
  rw [expMeasure, gammaMeasure, withDensity_apply _ measurableSet_Iio]
  exact lintegral_exponentialPDF_of_nonpos le_rfl

lemma expMeasure_Ici_one_ne_zero {r : ℝ} (hr : 0 < r) : expMeasure r (Ici 1) ≠ 0 := by
  haveI := isProbabilityMeasure_expMeasure hr
  have h1 : expMeasure r (Iic 1) = ENNReal.ofReal (1 - Real.exp (-(r * 1))) := by
    rw [← ofReal_cdf, cdf_expMeasure_eq hr, if_pos zero_le_one]
  have h2 : expMeasure r (Iic 1)ᶜ = 1 - ENNReal.ofReal (1 - Real.exp (-(r * 1))) := by
    rw [prob_compl_eq_one_sub measurableSet_Iic, h1]
  have h3 : (Iic (1 : ℝ))ᶜ ⊆ Ici 1 := by
    intro x hx; simp only [mem_compl_iff, mem_Iic, not_le] at hx; exact hx.le
  intro h0
  have h4 := measure_mono (μ := expMeasure r) h3
  rw [h0, h2, nonpos_iff_eq_zero, tsub_eq_zero_iff_le, ENNReal.one_le_ofReal] at h4
  have := Real.exp_pos (-(r * 1))
  linarith

lemma ae_tendsto_partialSum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : ℕ} {b : ℕ∞} {lam : ℝ} (hN : 1 ≤ N) (hlam : 0 ≤ lam)
    (sys : System P N b lam) :
    ∀ᵐ ω ∂P, Tendsto (BellWilliams2001.ThresholdPolicy.partialSum (fun j => sys.ξ j 0 ω))
      atTop atTop := by
  have hr : 0 < lam + N := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  have hnonneg : ∀ᵐ ω ∂P, ∀ j, 0 ≤ sys.ξ j 0 ω := by
    rw [ae_all_iff]
    intro j
    rw [ae_iff]
    have : {ω | ¬ 0 ≤ sys.ξ j 0 ω} = sys.ξ j 0 ⁻¹' Iio 0 := by
      ext ω; simp
    rw [this, ← Measure.map_apply (sys.measurable_ξ j 0) measurableSet_Iio, sys.law_clock j]
    exact expMeasure_Iio_zero _
  set s : ℕ → Set Ω := fun j => {ω | 1 ≤ sys.ξ (j + 1) 0 ω} with hs
  have hsm : ∀ j, MeasurableSet (s j) := fun j =>
    measurableSet_le measurable_const (sys.measurable_ξ (j + 1) 0)
  have hPs : ∀ j, P (s j) = expMeasure (lam + N) (Ici 1) := by
    intro j
    have : s j = sys.ξ (j + 1) 0 ⁻¹' Ici 1 := by ext ω; simp [hs]
    rw [this, ← Measure.map_apply (sys.measurable_ξ (j + 1) 0) measurableSet_Ici,
      sys.law_clock (j + 1)]
  have hind : iIndepSet s P := by
    have hf := sys.iIndep_ξ.precomp (g := fun j : ℕ => (j + 1, 0))
      (fun a b h => by simpa using congrArg Prod.fst h)
    rw [iIndepFun_iff_iIndep] at hf
    rw [iIndepSet_iff, ]
    intro S f hf'
    rw [iIndep_iff] at hf
    apply hf S
    intro i hi
    have hle : MeasurableSpace.generateFrom {s i} ≤
        MeasurableSpace.comap (sys.ξ (i + 1) 0) inferInstance := by
      apply MeasurableSpace.generateFrom_le
      intro u hu
      rw [mem_singleton_iff] at hu
      subst hu
      exact ⟨Ici 1, measurableSet_Ici, by ext ω; simp [hs]⟩
    exact hle _ (hf' i hi)
  have hsum : ∑' j, P (s j) = ∞ := by
    simp_rw [hPs]
    exact ENNReal.tsum_const_eq_top_of_ne_zero (expMeasure_Ici_one_ne_zero hr)
  have hlim := measure_limsup_eq_one hsm hind hsum
  have hae : ∀ᵐ ω ∂P, ω ∈ limsup s atTop := by
    rw [ae_mem_iff_measure_eq (MeasurableSet.measurableSet_limsup hsm).nullMeasurableSet, hlim, measure_univ]
  filter_upwards [hnonneg, hae] with ω h0 hω
  apply tendsto_partialSum h0
  rw [mem_limsup_iff_frequently_mem] at hω
  exact hω

end PowerOfDUniversality.Fluid.CadAux

open PowerOfDUniversality.Fluid PowerOfDUniversality.Fluid.CadAux

theorem solution {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : ℕ} {b : ℕ∞} {lam : ℝ} (hN : 1 ≤ N) (hlam : 0 ≤ lam) (sys : System P N b lam)
    (pol : Scheme) : ∀ᵐ ω ∂P, IsCadlagL1 (fun t => sys.fluid pol ω t) := by
  filter_upwards [ae_tendsto_partialSum hN hlam sys] with ω hω
  set g : ℕ → ℕ → ℝ := fun n i => ((sys.stateSeq pol ω n).Q i : ℝ) / N with hg
  have hcount : ∀ t, sys.count ω t =
      sSup {n | BellWilliams2001.ThresholdPolicy.partialSum (fun j => sys.ξ j 0 ω) n ≤ t} := by
    intro t
    unfold System.count eventCount
    exact renewalCount_toNat' _ _
  have : (fun t => sys.fluid pol ω t) = fun t =>
      g (sSup {n | BellWilliams2001.ThresholdPolicy.partialSum (fun j => sys.ξ j 0 ω) n ≤ t}) := by
    funext t
    rw [← hcount t]
    rfl
  rw [this]
  exact isCadlagL1_of_count hω g
