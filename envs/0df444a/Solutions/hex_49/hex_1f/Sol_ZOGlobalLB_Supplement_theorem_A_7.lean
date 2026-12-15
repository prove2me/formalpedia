-- Prove2me | solution 1 for ZOGlobalLB.Supplement.theorem_A_7
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:03:41.534678+00:00
-- url     : https://prove2.me/submissions/d0b11001-980a-4071-adb8-8455d3d26924

import Mathlib
import Definitions.hex_ab.hex_ae.Def_ThompsonTutorial_InfoRatio_mutualInfo
import Definitions.hex_45.hex_87.Def_RegretBandits_Stochastic_klBernoulli

open MeasureTheory ProbabilityTheory
open scoped ENNReal EReal

universe u v

open InformationTheory in
/-- Jensen on one cell. -/
lemma cell_jensen {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (hμν : μ ≪ ν)
    (hint : Integrable (fun x ↦ klFun (μ.rnDeriv ν x).toReal) ν)
    (A : Set α) (hb : 0 < ν.real A) :
    μ.real A * Real.log (μ.real A / ν.real A) + ν.real A - μ.real A ≤
      ∫ x in A, klFun (μ.rnDeriv ν x).toReal ∂ν := by
  have h0 : ν A ≠ 0 := by
    intro h; rw [measureReal_def, h] at hb; simp at hb
  have hri : Integrable (fun x ↦ (μ.rnDeriv ν x).toReal) ν := Measure.integrable_toReal_rnDeriv
  have hJ := (convexOn_klFun).map_set_average_le (μ := ν) (t := A)
    (f := fun x ↦ (μ.rnDeriv ν x).toReal) continuous_klFun.continuousOn isClosed_Ici h0
    (measure_ne_top _ _) (Filter.Eventually.of_forall fun x ↦ ENNReal.toReal_nonneg)
    hri.integrableOn hint.integrableOn
  rw [setAverage_eq, setAverage_eq, Measure.setIntegral_toReal_rnDeriv hμν A] at hJ
  simp only [smul_eq_mul] at hJ
  have hb' : ν.real A ≠ 0 := hb.ne'
  have e : (ν.real A)⁻¹ * μ.real A = μ.real A / ν.real A := by field_simp
  rw [e, klFun_apply] at hJ
  have h2 := mul_le_mul_of_nonneg_left hJ hb.le
  rw [← mul_assoc, mul_inv_cancel₀ hb', one_mul] at h2
  have e2 : ν.real A * (μ.real A / ν.real A * Real.log (μ.real A / ν.real A) + 1
      - μ.real A / ν.real A) =
      μ.real A * Real.log (μ.real A / ν.real A) + ν.real A - μ.real A := by
    field_simp
  linarith [e2 ▸ h2]

open InformationTheory in
lemma klBern_le_klDiv {α : Type*} [MeasurableSpace α] (μ ν : Measure α) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure ν] (E : Set α) (hE : MeasurableSet E)
    (hq0 : 0 < ν.real E) (hq1 : ν.real E < 1) :
    ENNReal.ofReal (RegretBandits.Stochastic.klBern (μ.real E) (ν.real E)) ≤ klDiv μ ν := by
  by_cases htop : klDiv μ ν = ∞
  · rw [htop]; exact le_top
  obtain ⟨hμν, hllr⟩ := klDiv_ne_top_iff.mp htop
  have hint : Integrable (fun x ↦ klFun (μ.rnDeriv ν x).toReal) ν :=
    (integrable_klFun_rnDeriv_iff hμν).mpr hllr
  rw [klDiv_eq_integral_klFun, if_pos ⟨hμν, hllr⟩]
  apply ENNReal.ofReal_le_ofReal
  have hνc : ν.real Eᶜ = 1 - ν.real E := by
    rw [measureReal_compl hE]; simp
  have hμc : μ.real Eᶜ = 1 - μ.real E := by
    rw [measureReal_compl hE]; simp
  have h1 := cell_jensen μ ν hμν hint E hq0
  have h2 := cell_jensen μ ν hμν hint Eᶜ (by rw [hνc]; linarith)
  rw [hνc, hμc] at h2
  have hsplit := integral_add_compl hE hint
  unfold RegretBandits.Stochastic.klBern
  linarith

lemma klBern_lower (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hq0 : 0 < q) (hq1 : q < 1) :
    p * Real.log (1 / q) - Real.log 2 ≤ RegretBandits.Stochastic.klBern p q := by
  unfold RegretBandits.Stochastic.klBern
  have hH := Real.binEntropy_le_log_two (p := p)
  rw [Real.binEntropy] at hH
  rw [Real.log_inv, Real.log_inv] at hH
  have e1 : p * Real.log (p / q) = p * Real.log p - p * Real.log q := by
    rcases eq_or_lt_of_le hp0 with h | h
    · rw [← h]; simp
    · rw [Real.log_div h.ne' hq0.ne']; ring
  have e2 : (1 - p) * Real.log ((1 - p) / (1 - q)) =
      (1 - p) * Real.log (1 - p) - (1 - p) * Real.log (1 - q) := by
    rcases eq_or_lt_of_le hp1 with h | h
    · rw [h]; simp
    · rw [Real.log_div (by linarith) (by linarith)]; ring
  have e3 : Real.log (1 / q) = - Real.log q := by rw [one_div, Real.log_inv]
  have h4 : (1 - p) * Real.log (1 - q) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith) (Real.log_nonpos (by linarith) (by linarith))
  rw [e1, e2, e3]
  linarith

theorem solution (X : Type u) (Y : Type v) [MeasurableSpace X] [MeasurableSpace Y]
    (PXY : Measure (X × Y)) [IsProbabilityMeasure PXY]
    (E : Set (X × Y)) (hE : MeasurableSet E) :
    let Q := (PXY.map Prod.fst).prod (PXY.map Prod.snd)
    let p := (PXY E).toReal
    let q := (Q E).toReal
    0 < q → q < 1 →
      (ThompsonTutorial.InfoRatio.mutualInfo PXY Prod.fst Prod.snd : EReal) =
          (InformationTheory.klDiv PXY Q : EReal) ∧
      (ENNReal.ofReal (RegretBandits.Stochastic.klBern p q) : EReal) ≤
          (InformationTheory.klDiv PXY Q : EReal) ∧
      p * Real.log (1 / q) - Real.log 2 ≤ RegretBandits.Stochastic.klBern p q := by
  intro Q p q hq0 hq1
  haveI : IsProbabilityMeasure (PXY.map Prod.fst) :=
    Measure.isProbabilityMeasure_map measurable_fst.aemeasurable
  haveI : IsProbabilityMeasure (PXY.map Prod.snd) :=
    Measure.isProbabilityMeasure_map measurable_snd.aemeasurable
  haveI : IsProbabilityMeasure Q := by infer_instance
  refine ⟨?_, ?_, ?_⟩
  · unfold ThompsonTutorial.InfoRatio.mutualInfo
    have : (fun ω : X × Y => (ω.1, ω.2)) = id := rfl
    rw [this, Measure.map_id]
  · exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr (klBern_le_klDiv PXY Q E hE hq0 hq1)
  · refine klBern_lower p q ENNReal.toReal_nonneg ?_ hq0 hq1
    have : PXY.real E ≤ 1 := measureReal_le_one
    exact this
