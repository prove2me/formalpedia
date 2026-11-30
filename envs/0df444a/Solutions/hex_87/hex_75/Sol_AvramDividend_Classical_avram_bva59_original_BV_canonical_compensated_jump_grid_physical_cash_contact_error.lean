-- Prove2me | solution 1 for AvramDividend.Classical.avram_bva59_original_BV_canonical_compensated_jump_grid_physical_cash_contact_error
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-12T13:14:27.924202+00:00
-- url     : https://prove2.me/submissions/b7ac8005-ab1c-4dc8-9d16-354f620c4e93
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Probability.Process.Filtration
import Theorems.hex_54.hex_e4.Thm_AvramDividend_Classical_avram_bva60_original_BV_any_cofinal_band_uniform_compensated_jump_integrable_centered
import Theorems.hex_09.hex_2f.Thm_AvramDividend_Classical_avram_p3_comp9_original_strict_cash_compensator_positive_excess_L1
import Theorems.hex_8b.hex_63.Thm_AvramDividend_Classical_avram_bva62_original_BV_canonical_compensated_uniform_grid_exact_positive_cash_excess_L1
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open Classical MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t → (t : ℝ≥0∞) < ruinTime X x D ω → 0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0), (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) → rightLimit D t ω - D t ω ≤ w (riskProcess X x D t ω) -
        w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (T : ℝ) (hT : 0 < T)
    (hInfinite : ¬ X.ν (Iio (0 : ℝ)) < ⊤)
    (u : ℕ → ℕ → ℝ≥0)
    (hu0 : ∀ n, u n 0 = 0)
    (huniform : ∀ n i, (u n i : ℝ) = T * (i : ℝ) / ((n : ℝ) + 2))
    (a b : ℕ → ℝ)
    (ha : ∀ n, 0 < a n)
    (ha2 : ∀ n, a n ≤ 2)
    (hab : ∀ n, a n ≤ b n)
    (hinside : ∀ n, Icc (a n / 2) (b n) ⊆ {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hcover : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      ∃ N : ℕ, ∀ n ≥ N, y ∈ Icc (a n) (b n)) :
    let δ : ℕ → ℝ := fun n => T / ((n : ℝ) + 2)
    let S : ℝ≥0 := ⟨T, le_of_lt hT⟩
    let F : ℕ → Ω → ℝ := fun n ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio (T - δ n), ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal +
      (if (S : ℝ≥0∞) < ruinTime X x D ω then Real.exp (-(q * T)) * w (riskProcess X x D S ω) else 0)
    let N : ℕ → Ω → ℝ := fun n ω =>
      let M : ℝ≥0 → Ω → ℝ := fun S ω =>
        let τ : Ω → ℝ≥0 := fun ω' => (min (ruinTime X x D ω') (S : ℝ≥0∞)).toNNReal
        let E : Set (ℝ≥0 × Ω) := {p | (p.1 : ℝ≥0∞) ≤ (τ p.2 : ℝ≥0∞) ∧ Function.leftLim (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1 ∈ Icc (a n) (b n)}
        let G : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p => if p.1 ∈ E ∧ p.2 < 0 then Real.exp (-(q * (p.1.1 : ℝ))) *
            (w (Function.leftLim (fun s : ℝ≥0 => x + X.X s p.1.2 - rightLimit D s p.1.2) p.1.1 + p.2) - w (Function.leftLim
              (fun s : ℝ≥0 => x + X.X s p.1.2 - rightLimit D s p.1.2) p.1.1)) else 0
        let H : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p => if (p.1.1 : ℝ≥0∞) ≤ (τ p.1.2 : ℝ≥0∞) then G p else 0
        let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω' => ((Measure.count.restrict {v : ℝ≥0 | 0 < v ∧ X.X v ω' - Function.leftLim (fun r : ℝ≥0 => X.X r ω') v ≠ 0}).map
            (fun v : ℝ≥0 => (v, X.X v ω' - Function.leftLim (fun r : ℝ≥0 => X.X r ω') v)))
        (∫ p, H ((p.1, ω), p.2) ∂(NX ω)) -
        (∫ t, ∫ z, H ((t, ω), z) ∂(X.ν.restrict (Iio (0 : ℝ))) ∂(((volume : Measure ℝ).restrict (Icc 0 (S : ℝ))).map Real.toNNReal))
      (Finset.sum (Finset.range (n + 1)) (fun i => M (u n (i + 1)) ω - M (u n i) ω)) + (0 : ℝ)
    ∃ ErrCell ErrContact : ℕ → Ω → ℝ, (∀ m, Integrable (fun ω => max (ErrCell m ω) 0) P) ∧ (∀ m, Integrable (fun ω => max (ErrContact m ω) 0) P) ∧ (∀ m, ∀ᵐ ω ∂P,
        F m ω ≤ w x + N m ω + max (ErrCell m ω) 0 + max (ErrContact m ω) 0) ∧ Tendsto (fun m => ∫ ω, max (ErrCell m ω) 0 + max (ErrContact m ω) 0 ∂P)
        atTop (𝓝 (0 : ℝ)) := by
  letI : IsProbabilityMeasure P := X.isProbability
  intro δ S F N
  have hIntN : ∀ m : ℕ, Integrable (N m) P := by
    intro m
    exact (avram_bva60_original_BV_any_cofinal_band_uniform_compensated_jump_integrable_centered
      X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth hw_gen hw_grad
      x hx hxc D hD hw_nonneg hjump T hT hInfinite
      u hu0 huniform a b ha ha2 hab hinside hcover m).1
  have hZero : ∀ m : ℕ, Integrable ((fun _ _ => (0 : ℝ)) m) P := by
    intro m
    exact integrable_const (0 : ℝ)
  have hExcessI : ∀ m : ℕ,
      Integrable (fun ω => max (F m ω - (w x + N m ω)) 0) P := by
    intro m
    have hi :=
      avram_p3_comp9_original_strict_cash_compensator_positive_excess_L1
        X hBV x C D hD w hw_cont hw_neg q hq T hT hw_nonneg
        (fun _ _ => 0) N hZero hIntN m
    simpa only [zero_add] using hi
  have hLimit :=
    avram_bva62_original_BV_canonical_compensated_uniform_grid_exact_positive_cash_excess_L1
      X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth hw_gen hw_grad
      x hx hxc D hD hw_nonneg hjump T hT hInfinite
      u hu0 huniform a b ha ha2 hab hinside hcover
  refine ⟨(fun m ω => max (F m ω - (w x + N m ω)) 0),
    (fun _ _ => 0), ?_, ?_, ?_, ?_⟩
  · intro m
    simpa using hExcessI m
  · intro m
    simpa using (integrable_const (0 : ℝ) :
      Integrable (fun _ : Ω => (0 : ℝ)) P)
  · intro m
    exact Filter.Eventually.of_forall (fun ω => by
      have hh : F m ω - (w x + N m ω) ≤
          max (F m ω - (w x + N m ω)) 0 := le_max_left _ _
      simp only [max_assoc, max_self, add_zero]
      linarith)
  · simp only [max_assoc, max_self, add_zero]
    exact hLimit
