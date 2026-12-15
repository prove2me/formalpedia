-- Prove2me | solution 1 for ConvBoundsQA.eq_EC_6
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:41:19.121848+00:00
-- url     : https://prove2.me/submissions/a1e7b642-9b7c-4ce7-99d1-072a6e5c5fe3

import Mathlib
import Definitions.hex_c1.hex_85.Def_ConvBoundsQA_qPlus
import Definitions.hex_f2.hex_c1.Def_ConvBoundsQA_Lam

open MeasureTheory

open ConvBoundsQA

lemma ec6_refl_mem {n : ℕ} (μ : Fin n → Measure ℝ) (ν : Measure ℝ) (hν : ν ∈ Lam μ) :
    ν.map (fun x => -x) ∈ Lam (fun i => (μ i).map (fun x => -x)) := by
  obtain ⟨π, ⟨hπ, hm⟩, rfl⟩ := hν
  refine ⟨π.map (fun x => -x), ⟨?_, ?_⟩, ?_⟩
  · exact Measure.isProbabilityMeasure_map (by fun_prop)
  · intro i
    beta_reduce
    rw [← hm i, Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    rfl
  · unfold aggLaw
    rw [Measure.map_map (by fun_prop) (by fun_prop), Measure.map_map (by fun_prop) (by fun_prop)]
    congr 1
    funext x
    simp [Finset.sum_neg_distrib]

lemma ec6_quant (ν : Measure ℝ) [IsProbabilityMeasure ν] (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t < 1) :
    qPlus t ν = -qMinus (1 - t) (ν.map (fun x => -x)) := by
  have key : ∀ y : ℝ, ENNReal.ofReal (1 - t) ≤ ν.map (fun x => -x) (Set.Iic y) ↔
      ν (Set.Iio (-y)) ≤ ENNReal.ofReal t := by
    intro y
    rw [Measure.map_apply (by fun_prop) measurableSet_Iic]
    have h1 : (fun x : ℝ => -x) ⁻¹' Set.Iic y = Set.Ici (-y) := by
      ext x; simp
    rw [h1]
    have h2 : ν (Set.Iio (-y)) + ν (Set.Ici (-y)) = 1 := by
      rw [← Set.compl_Iio, measure_add_measure_compl measurableSet_Iio, measure_univ]
    have h3 : ENNReal.ofReal t + ENNReal.ofReal (1 - t) = 1 := by
      rw [← ENNReal.ofReal_add ht0 (by linarith)]; simp
    have hf : ν (Set.Iio (-y)) ≠ ⊤ := measure_ne_top _ _
    have hf2 : ν (Set.Ici (-y)) ≠ ⊤ := measure_ne_top _ _
    constructor
    · intro h
      by_contra hc
      push Not at hc
      have : ENNReal.ofReal t + ENNReal.ofReal (1 - t) < ν (Set.Iio (-y)) + ν (Set.Ici (-y)) :=
        ENNReal.add_lt_add_of_lt_of_le ENNReal.ofReal_ne_top hc h
      rw [h2, h3] at this
      exact lt_irrefl _ this
    · intro h
      by_contra hc
      push Not at hc
      have : ν (Set.Iio (-y)) + ν (Set.Ici (-y)) < ENNReal.ofReal t + ENNReal.ofReal (1 - t) :=
        ENNReal.add_lt_add_of_le_of_lt hf h hc
      rw [h2, h3] at this
      exact lt_irrefl _ this
  unfold qPlus qMinus
  apply le_antisymm
  · by_contra hc
    push Not at hc
    obtain ⟨d, hd1, hd2⟩ := EReal.lt_iff_exists_real_btwn.mp hc
    have hdA : ¬ ENNReal.ofReal t < ν (Set.Iic d) := by
      intro h
      have := sInf_le (Set.mem_image_of_mem (fun x : ℝ => (x : EReal)) (show d ∈ {x : ℝ | ENNReal.ofReal t < ν (Set.Iic x)} from h))
      exact absurd hd2 (not_lt.mpr this)
    push Not at hdA
    have hB : ENNReal.ofReal (1 - t) ≤ ν.map (fun x => -x) (Set.Iic (-d)) := by
      rw [key, neg_neg]
      exact le_trans (measure_mono Set.Iio_subset_Iic_self) hdA
    have := sInf_le (Set.mem_image_of_mem (fun x : ℝ => (x : EReal)) (show (-d) ∈ {x : ℝ | ENNReal.ofReal (1 - t) ≤ ν.map (fun x => -x) (Set.Iic x)} from hB))
    have h4 := EReal.neg_le_neg_iff.mpr this
    rw [EReal.coe_neg, neg_neg] at h4
    exact absurd hd1 (not_lt.mpr h4)
  · apply le_sInf
    rintro _ ⟨x, hx, rfl⟩
    rw [EReal.neg_le]
    apply le_sInf
    rintro _ ⟨y, hy, rfl⟩
    rw [← EReal.coe_neg, EReal.coe_le_coe_iff]
    by_contra hc
    push Not at hc
    have hy' := (key y).mp hy
    have : ν (Set.Iic x) ≤ ν (Set.Iio (-y)) := measure_mono (fun z hz => by
      simp only [Set.mem_Iic] at hz; simp only [Set.mem_Iio]; linarith)
    exact absurd hx (not_lt.mpr (this.trans hy'))

theorem solution {n : ℕ} (μ : Fin n → Measure ℝ) [∀ i, IsProbabilityMeasure (μ i)] (t : ℝ)
    (ht0 : 0 ≤ t) (ht1 : t < 1) :
    (⨆ ν ∈ Lam μ, qPlus t ν) = -(⨅ ν ∈ Lam (fun i => (μ i).map (fun x => -x)), qMinus (1 - t) ν) := by
  have hprob : ∀ (m : Fin n → Measure ℝ) (ν : Measure ℝ), ν ∈ Lam m → IsProbabilityMeasure ν := by
    rintro m ν ⟨π, ⟨hπ, -⟩, rfl⟩
    exact Measure.isProbabilityMeasure_map (by fun_prop)
  apply le_antisymm
  · apply iSup₂_le
    intro ν hν
    have := hprob _ _ hν
    rw [ec6_quant ν t ht0 ht1, EReal.neg_le_neg_iff]
    exact iInf₂_le _ (ec6_refl_mem μ ν hν)
  · rw [EReal.neg_le]
    apply le_iInf₂
    intro ν hν
    have := hprob _ _ hν
    rw [EReal.neg_le]
    have hmem := ec6_refl_mem _ _ hν
    have hμ : (fun i => ((μ i).map (fun x => -x)).map (fun x => -x)) = μ := by
      funext i
      rw [Measure.map_map (by fun_prop) (by fun_prop)]
      have : ((fun x : ℝ => -x) ∘ fun x => -x) = id := by funext x; simp
      rw [this, Measure.map_id]
    rw [hμ] at hmem
    have := hprob _ _ hmem
    have h5 := ec6_quant (ν.map (fun x => -x)) t ht0 ht1
    rw [Measure.map_map (by fun_prop) (by fun_prop)] at h5
    have : ((fun x : ℝ => -x) ∘ fun x => -x) = id := by funext x; simp
    rw [this, Measure.map_id] at h5
    rw [← h5]
    exact le_iSup₂ (f := fun ν (_ : ν ∈ Lam μ) => qPlus t ν) _ hmem
