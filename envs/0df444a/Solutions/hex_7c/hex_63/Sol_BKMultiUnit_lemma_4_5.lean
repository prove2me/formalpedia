-- Prove2me | solution 1 for BKMultiUnit.lemma_4_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T16:51:46.751428+00:00
-- url     : https://prove2.me/submissions/31164ad2-c620-4555-9eb0-b1b7e8bcf6aa

import Definitions.hex_00.hex_72.Def_BKMultiUnit_IsValueDist
import Definitions.hex_10.hex_4a.Def_BKMultiUnit_revenueCurve

open MeasureTheory BKMultiUnit Set Filter
open scoped ENNReal Topology

private lemma cmono (μ : Measure ℝ) [IsProbabilityMeasure μ] : Monotone (cdfLeft μ) :=
  fun _ _ h => ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono (Iio_subset_Iio h))

private lemma cap (μ : Measure ℝ) [IsProbabilityMeasure μ] {q : ℝ} (hq : 0 < q) :
    BddAbove {v : ℝ | cdfLeft μ v ≤ 1 - q} := by
  have h : ∃ x : ℝ, 1 - q < cdfLeft μ x := by
    by_contra! hh
    have hmono : Monotone (Iio : ℝ → Set ℝ) := fun _ _ => Iio_subset_Iio
    have hsup := hmono.measure_iUnion (μ := μ)
    rw [iUnion_Iio,measure_univ] at hsup
    have H : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (1-q) := by
      rw [hsup]
      exact iSup_le fun x => by
        simpa [cdfLeft, ENNReal.ofReal_toReal (measure_ne_top _ _)] using ENNReal.ofReal_le_ofReal (hh x)
    simpa using (ENNReal.ofReal_lt_one.mpr (by linarith : 1-q < 1)).not_ge H
  obtain ⟨x,hx⟩ := h
  exact ⟨x, fun v hv => le_of_not_gt fun h => hx.not_ge ((cmono μ h.le).trans hv)⟩

private lemma zeroMem {μ : Measure ℝ} (h : IsValueDist μ) {q : ℝ} (hq : q ≤ 1) :
    (0 : ℝ) ∈ {v : ℝ | cdfLeft μ v ≤ 1-q} := by
  simpa [cdfLeft,h.2] using sub_nonneg.mpr hq

theorem solution (μ₁ μ₂ : Measure ℝ) (h₁ : IsValueDist μ₁) (h₂ : IsValueDist μ₂) :
    (∀ v : ℝ, cdfLeft μ₂ v ≤ cdfLeft μ₁ v) ↔
      ∀ q ∈ Set.Icc (0 : ℝ) 1, revenueCurve μ₁ q ≤ revenueCurve μ₂ q := by
  let := h₁.1
  let := h₂.1
  constructor
  · intro h
    have H (q : ℝ) (hq : 0 < q ∧ q ≤ 1) :
        ENNReal.ofReal (q * upperQuantile μ₁ q) ≤ ENNReal.ofReal (q * upperQuantile μ₂ q) :=
      ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
        (csSup_le_csSup (cap μ₂ hq.1) ⟨0,zeroMem h₁ hq.2⟩ (fun v hv => (h v).trans hv)) hq.1.le)
    intro q hq
    rcases eq_or_lt_of_le hq.1 with rfl | hp
    · simp only [revenueCurve,lt_irrefl,false_and,if_false,if_true]
      refine Filter.limsup_le_limsup ?_
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (zero_lt_one : (0:ℝ)<1))] with x hx hx'
      exact H x ⟨hx,le_of_lt hx'⟩
    · simpa [revenueCurve,hp,hq.2] using H q ⟨hp,hq.2⟩
  · intro h v
    by_contra! bad
    let q := 1 - cdfLeft μ₁ v
    have hle : cdfLeft μ₂ v ≤ 1 := by
      simpa [cdfLeft] using ENNReal.toReal_mono (by simp : (1:ℝ≥0∞) ≠ ⊤) (prob_le_one (μ := μ₂) (s := Iio v))
    have hq : 0 < q ∧ q ≤ 1 := ⟨sub_pos.mpr (bad.trans_le hle), sub_le_self _ ENNReal.toReal_nonneg⟩
    have hv : v ≤ upperQuantile μ₁ q := le_csSup (cap μ₁ hq.1) (by simp [q])
    have h0 : 0 ≤ upperQuantile μ₁ q := le_csSup (cap μ₁ hq.1) (zeroMem h₁ hq.2)
    have h02 : 0 ≤ upperQuantile μ₂ q := le_csSup (cap μ₂ hq.1) (zeroMem h₂ hq.2)
    have hr := h q ⟨hq.1.le,hq.2⟩
    simp only [revenueCurve, if_pos hq] at hr
    have hv₂ : v ≤ upperQuantile μ₂ q := hv.trans ((mul_le_mul_iff_right₀ hq.1).mp
      ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hq.1.le h02)).mp hr))
    have H (x : Iio v) : cdfLeft μ₂ x ≤ cdfLeft μ₁ v := by
      by_contra! hh
      have : upperQuantile μ₂ q ≤ x := csSup_le ⟨0,zeroMem h₂ hq.2⟩ fun y hy =>
        le_of_not_gt fun hyx => by
          have := (cmono μ₂ hyx.le).trans hy
          simp [q] at this
          linarith
      exact x.2.not_ge (hv₂.trans this)
    have hm : Monotone (fun x : Iio v => Iio (x : ℝ)) := fun _ _ h => Iio_subset_Iio h
    have hu : (⋃ x : Iio v, Iio (x : ℝ)) = Iio v := by
      ext y
      simp only [mem_iUnion,mem_Iio]
      exact ⟨fun ⟨x,hx⟩ => hx.trans x.2, fun hy => by
        obtain ⟨x,hx,hx'⟩ := exists_between hy
        exact ⟨⟨x,hx'⟩,hx⟩⟩
    apply bad.not_ge
    unfold cdfLeft
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    rw [← hu,hm.measure_iUnion,hu]
    exact iSup_le fun x => (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mp (H x)
