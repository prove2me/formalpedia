-- Prove2me | solution 1 for SeqRankAgg.Optimality.lemma_9
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:37:21.053392+00:00
-- url     : https://prove2.me/submissions/e2098826-fe4b-4502-a43e-1ae0753c32db

import Mathlib

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal

theorem solution {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Wset : Set (Fin m → ℝ)) (hW : IsCompact Wset)
    (δb : ℝ) (hδb : 0 < δb)
    (hA2 : ∀ θ ∈ Wset, ∀ s : ℝ, 0 < s →
      min (δb * s ^ m) 1 ≤ (volume (Metric.ball θ s ∩ Wset)).toReal)
    (ζ : Ω → (Fin m → ℝ) → ℝ) (hζ : Measurable (Function.uncurry ζ))
    (κL : ℝ) (hκL : 0 < κL)
    (hLip : ∀ᵐ ω ∂P, ∀ θ ∈ Wset, ∀ θ' ∈ Wset, |ζ ω θ - ζ ω θ'| ≤ κL * ‖θ - θ'‖)
    (b γ : ℝ) (hγ : 0 < γ) (hguard : δb * (γ / κL) ^ m ≤ 1) :
    P {ω | ∃ θ ∈ Wset, b ≤ ζ ω θ} ≤
      (∫⁻ θ in Wset, P {ω | b - γ ≤ ζ ω θ}) *
        ENNReal.ofReal (κL ^ m / (γ ^ m * δb)) := by
  set r := γ / κL with hr
  have hrpos : 0 < r := div_pos hγ hκL
  set v := δb * r ^ m with hv
  have hvpos : 0 < v := mul_pos hδb (pow_pos hrpos m)
  set G : Set ((Fin m → ℝ) × Ω) := {q | b - γ ≤ ζ q.2 q.1} with hG
  have hGm : MeasurableSet G := by
    have : Measurable fun q : (Fin m → ℝ) × Ω => ζ q.2 q.1 := hζ.comp measurable_swap
    exact measurableSet_le measurable_const this
  set μ := volume.restrict Wset with hμ
  set S : Ω → ℝ≥0∞ := fun ω => μ ((fun θ => (θ, ω)) ⁻¹' G) with hS
  have hSm : Measurable S := measurable_measure_prodMk_right hGm
  -- Fubini
  have hfub : (∫⁻ θ in Wset, P {ω | b - γ ≤ ζ ω θ}) = ∫⁻ ω, S ω ∂P := by
    have h1 := Measure.prod_apply (μ := μ) (ν := P) hGm
    have h2 := Measure.prod_apply_symm (μ := μ) (ν := P) hGm
    rw [h1] at h2
    exact h2
  -- pointwise lower bound
  have hWm : MeasurableSet Wset := hW.isClosed.measurableSet
  have hlow : ∀ᵐ ω ∂P, ω ∈ {ω | ∃ θ ∈ Wset, b ≤ ζ ω θ} → ENNReal.ofReal v ≤ S ω := by
    filter_upwards [hLip] with ω hω
    rintro ⟨θ0, hθ0, hb⟩
    have hball := hA2 θ0 hθ0 r hrpos
    have hmin : min v 1 = v := min_eq_left (by simpa [hv, hr] using hguard)
    rw [hmin] at hball
    have hfin : volume (Metric.ball θ0 r ∩ Wset) ≠ ⊤ :=
      (measure_mono Set.inter_subset_right).trans_lt hW.measure_lt_top |>.ne
    calc ENNReal.ofReal v ≤ ENNReal.ofReal (volume (Metric.ball θ0 r ∩ Wset)).toReal :=
          ENNReal.ofReal_le_ofReal hball
      _ = volume (Metric.ball θ0 r ∩ Wset) := ENNReal.ofReal_toReal hfin
      _ ≤ S ω := by
          simp only [hS, hμ]
          rw [Measure.restrict_apply' hWm]
          apply measure_mono
          rintro θ ⟨hθb, hθW⟩
          refine ⟨?_, hθW⟩
          simp only [Set.mem_preimage, hG, Set.mem_setOf_eq]
          have h1 := hω θ hθW θ0 hθ0
          have h2 : ‖θ - θ0‖ < r := by rw [← dist_eq_norm]; exact hθb
          have h3 : κL * ‖θ - θ0‖ ≤ γ := by
            have := mul_lt_mul_of_pos_left h2 hκL
            rw [hr, mul_div_cancel₀ _ hκL.ne'] at this
            exact this.le
          have := (abs_le.mp (h1.trans h3)).1
          linarith
  calc P {ω | ∃ θ ∈ Wset, b ≤ ζ ω θ} ≤ P {ω | ENNReal.ofReal v ≤ S ω} :=
        measure_mono_ae hlow
    _ ≤ (∫⁻ ω, S ω ∂P) / ENNReal.ofReal v :=
        meas_ge_le_lintegral_div hSm.aemeasurable
          (by simpa using hvpos) ENNReal.ofReal_ne_top
    _ = (∫⁻ θ in Wset, P {ω | b - γ ≤ ζ ω θ}) *
        ENNReal.ofReal (κL ^ m / (γ ^ m * δb)) := by
        rw [hfub, div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos hvpos]
        congr 2
        rw [hv, hr, div_pow]
        field_simp
