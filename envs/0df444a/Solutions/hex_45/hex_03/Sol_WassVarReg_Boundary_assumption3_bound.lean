-- Prove2me | solution 1 for WassVarReg.Boundary.assumption3_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T17:04:47.455387+00:00
-- url     : https://prove2.me/submissions/89cd8172-6422-4b05-898a-a9fc117fd385

import Mathlib
import Definitions.hex_50.hex_ed.Def_WassVarReg_Boundary_Setting

open MeasureTheory Filter Topology
open scoped ENNReal

theorem solution {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    [SecondCountableTopology Z]
    (Ptrue : ProbabilityMeasure Z) (F : Set (Z → ℝ)) (D : (Z → ℝ) → Set Z)
    (hD : ∀ f ∈ F, IsClosed (D f) ∧ (Ptrue : Measure Z) (D f) = 0)
    (hA3 : WassVarReg.Boundary.Assumption3 Ptrue F D) :
    ∃ ρbar > 0, ∃ C > 0, ∀ ρ : ℝ, 0 ≤ ρ → ρ < ρbar → ∀ f ∈ F,
      ((Ptrue : Measure Z) {z | Metric.infEDist z (D f) < ENNReal.ofReal ρ}).toReal ≤ C * ρ := by
  unfold WassVarReg.Boundary.Assumption3 at hA3
  set L := Filter.limsup (fun δ : ℝ => ⨆ f ∈ F, ⨆ (_ : (D f).Nonempty),
      (Ptrue : Measure Z) {z | 0 < Metric.infEDist z (D f) ∧
        Metric.infEDist z (D f) < ENNReal.ofReal δ} / ENNReal.ofReal δ)
    (𝓝[>] (0 : ℝ)) with hL
  have hB : L < L + 1 := ENNReal.lt_add_right hA3.ne one_ne_zero
  have hBtop : L + 1 ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hA3.ne, ENNReal.one_ne_top⟩
  have hev := Filter.eventually_lt_of_limsup_lt hB
  obtain ⟨ε, hε, hεs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev
  refine ⟨ε, hε, (L + 1).toReal + 1, by positivity, ?_⟩
  intro ρ hρ0 hρε f hf
  rcases hρ0.eq_or_lt with h0 | hpos
  · subst h0
    simp
  rcases (D f).eq_empty_or_nonempty with hDe | hDn
  · simp [hDe]; positivity
  have hg := hεs ⟨hpos, hρε⟩
  simp only [Set.mem_ofPred_eq] at hg
  have h1 : (Ptrue : Measure Z) {z | 0 < Metric.infEDist z (D f) ∧
        Metric.infEDist z (D f) < ENNReal.ofReal ρ} / ENNReal.ofReal ρ ≤ L + 1 := by
    refine le_trans ?_ hg.le
    exact le_iSup₂_of_le f hf (le_iSup_of_le hDn le_rfl)
  have hρne : ENNReal.ofReal ρ ≠ 0 := by simpa using hpos
  have h2 : (Ptrue : Measure Z) {z | 0 < Metric.infEDist z (D f) ∧
        Metric.infEDist z (D f) < ENNReal.ofReal ρ} ≤ (L + 1) * ENNReal.ofReal ρ :=
    (ENNReal.div_le_iff hρne ENNReal.ofReal_ne_top).1 h1
  have hsub : {z | Metric.infEDist z (D f) < ENNReal.ofReal ρ} ⊆
      D f ∪ {z | 0 < Metric.infEDist z (D f) ∧ Metric.infEDist z (D f) < ENNReal.ofReal ρ} := by
    intro z hz
    by_cases hz0 : Metric.infEDist z (D f) = 0
    · left
      have := Metric.mem_closure_iff_infEDist_zero.2 hz0
      rwa [(hD f hf).1.closure_eq] at this
    · right
      exact ⟨pos_iff_ne_zero.2 hz0, hz⟩
  have h3 : (Ptrue : Measure Z) {z | Metric.infEDist z (D f) < ENNReal.ofReal ρ} ≤
      (L + 1) * ENNReal.ofReal ρ := by
    calc _ ≤ (Ptrue : Measure Z) (D f ∪ {z | 0 < Metric.infEDist z (D f) ∧
          Metric.infEDist z (D f) < ENNReal.ofReal ρ}) := measure_mono hsub
      _ ≤ (Ptrue : Measure Z) (D f) + (Ptrue : Measure Z) {z | 0 < Metric.infEDist z (D f) ∧
          Metric.infEDist z (D f) < ENNReal.ofReal ρ} := measure_union_le _ _
      _ ≤ _ := by rw [(hD f hf).2, zero_add]; exact h2
  have h4 := ENNReal.toReal_mono (ENNReal.mul_ne_top hBtop ENNReal.ofReal_ne_top) h3
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hρ0] at h4
  nlinarith
