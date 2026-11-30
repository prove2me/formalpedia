-- Prove2me | solution 1 for AvramDividend.Classical.avram_bva96_original_BV_positive_ruin_stopped_C1_cash_spatial_error
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-12T23:49:25.320244+00:00
-- url     : https://prove2.me/submissions/390726ee-a46f-4819-ae01-f0c4bb9c7fb8
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_5c.hex_19.Thm_AvramDividend_Classical_avram_bva_a22_survival_ruin_C1_cash_error
import Theorems.hex_87.hex_06.Thm_AvramDividend_Classical_avram_bva_a22_crossing_ruin_C1_cash_error
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open Classical MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) (hBV : X.BoundedVariation) (q : ℝ) (hq : 0 < q) (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C) (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0) (hw_neg : ∀ y < 0, w y = 0) (hw_smooth : ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}) (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0) (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y) (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C) (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D) (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t → (t : ℝ≥0∞) < ruinTime X x D ω → 0 ≤ w (riskProcess X x D t ω)) (hjump : ∀ ω (t : ℝ≥0), (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) → rightLimit D t ω - D t ω ≤ w (riskProcess X x D t ω) - w (riskProcess X x D t ω - (rightLimit D t ω - D t ω))) (T : ℝ) (hT : 0 < T)
    (hInfinite : ¬ X.ν (Iio (0 : ℝ)) < ⊤) (u : ℕ → ℕ → ℝ≥0) (hu0 : ∀ n, u n 0 = 0) (huniform : ∀ n i, (u n i : ℝ) = T * (i : ℝ) / ((n : ℝ) + 2)) (a b : ℕ → ℝ) (ha : ∀ n, 0 < a n) (ha2 : ∀ n, a n ≤ 2) (hab : ∀ n, a n ≤ b n) (hinside : ∀ n, Icc (a n / 2) (b n) ⊆ {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C}) (hcover : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → ∃ N : ℕ, ∀ n ≥ N, y ∈ Icc (a n) (b n)) :
    let δ : ℕ → ℝ := fun n => T / ((n : ℝ) + 2)
    let S : ℝ≥0 := ⟨T, le_of_lt hT⟩
    let F : ℕ → Ω → ℝ := fun n ω =>
      (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio (T - δ n),
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal +
      (if (S : ℝ≥0∞) < ruinTime X x D ω then
        Real.exp (-(q * T)) * w (riskProcess X x D S ω) else 0)
    let N : ℕ → Ω → ℝ := fun n ω =>
      let M : ℝ≥0 → Ω → ℝ := fun S ω =>
        let τ : Ω → ℝ≥0 := fun ω' =>
          (min (ruinTime X x D ω') (S : ℝ≥0∞)).toNNReal
        let E : Set (ℝ≥0 × Ω) := {p |
          (p.1 : ℝ≥0∞) ≤ (τ p.2 : ℝ≥0∞) ∧
          Function.leftLim
            (fun s : ℝ≥0 => x + X.X s p.2 - rightLimit D s p.2) p.1 ∈ Icc (a n) (b n)}
        let G : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
          if p.1 ∈ E ∧ p.2 < 0 then
            Real.exp (-(q * (p.1.1 : ℝ))) *
            (w (Function.leftLim
              (fun s : ℝ≥0 => x + X.X s p.1.2 - rightLimit D s p.1.2) p.1.1 + p.2) -
             w (Function.leftLim
              (fun s : ℝ≥0 => x + X.X s p.1.2 - rightLimit D s p.1.2) p.1.1))
          else 0
        let H : ((ℝ≥0 × Ω) × ℝ) → ℝ := fun p =>
          if (p.1.1 : ℝ≥0∞) ≤ (τ p.1.2 : ℝ≥0∞) then G p else 0
        let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω' =>
          ((Measure.count.restrict
            {v : ℝ≥0 | 0 < v ∧
              X.X v ω' - Function.leftLim (fun r : ℝ≥0 => X.X r ω') v ≠ 0}).map
            (fun v : ℝ≥0 => (v,
              X.X v ω' - Function.leftLim (fun r : ℝ≥0 => X.X r ω') v)))
        (∫ p, H ((p.1, ω), p.2) ∂(NX ω)) -
        (∫ t, ∫ z, H ((t, ω), z) ∂(X.ν.restrict (Iio (0 : ℝ)))
          ∂(((volume : Measure ℝ).restrict (Icc 0 (S : ℝ))).map Real.toNNReal))
      (Finset.sum (Finset.range (n + 1))
        (fun i => M (u n (i + 1)) ω - M (u n i) ω)) + (0 : ℝ)
    let Contact : ℕ → Ω → ℝ := fun n ω =>
      (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩
          Ioo ((min (ruinTime X x D ω) (S : ℝ≥0∞)).toReal - δ n)
              ((min (ruinTime X x D ω) (S : ℝ≥0∞)).toReal),
        ENNReal.ofReal (Real.exp (-(q * t)))
          ∂(dividendMeasure D ω)).toReal
    ∃ ErrSpatial : ℕ → Ω → ℝ, (∀ m, Integrable (fun ω => max (ErrSpatial m ω) 0) P) ∧ (∀ m, ∀ᵐ ω ∂P, ruinTime X x D ω ≠ 0 → F m ω ≤ w x + N m ω + max (ErrSpatial m ω) 0 + Contact m ω) ∧ Tendsto (fun m => ∫ ω, max (ErrSpatial m ω) 0 ∂P) atTop (𝓝 (0 : ℝ)) := by 
  intro δ S F N Contact
  obtain ⟨ES, hIS, hBS, hLS⟩ :=
    avram_bva_a22_survival_ruin_C1_cash_error
      X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth hw_gen
      hw_grad x hx hxc D hD hw_nonneg hjump T hT hInfinite u hu0
      huniform a b ha ha2 hab hinside hcover
  obtain ⟨EC, hIC, hBC, hLC⟩ :=
    avram_bva_a22_crossing_ruin_C1_cash_error
      X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth hw_gen
      hw_grad x hx hxc D hD hw_nonneg hjump T hT hInfinite u hu0
      huniform a b ha ha2 hab hinside hcover
  let Err : ℕ → Ω → ℝ := fun m ω => max (ES m ω) 0 + max (EC m ω) 0
  have hMax (m : ℕ) (ω : Ω) : max (Err m ω) 0 = Err m ω :=
    max_eq_left (add_nonneg (le_max_right _ _) (le_max_right _ _))
  refine ⟨Err, ?_, ?_, ?_⟩
  · intro m
    have heq :
        (fun ω => max (Err m ω) 0) =
        (fun ω => max (ES m ω) 0 + max (EC m ω) 0) := by
      funext ω; rw [hMax m ω]
    rw [heq]
    exact (hIS m).add (hIC m)
  · intro m
    filter_upwards [hBS m, hBC m] with ω hSω hCω
    intro hRu
    by_cases hs : (S : ℝ≥0∞) < ruinTime X x D ω
    · have hBound := hSω hs
      calc
        F m ω ≤ w x + N m ω + max (ES m ω) 0 + Contact m ω := hBound
        _ ≤ w x + N m ω + max (Err m ω) 0 + Contact m ω := by
          rw [hMax m ω]; dsimp [Err]
          linarith [le_max_right (EC m ω) (0 : ℝ)]
    · have hr : ruinTime X x D ω ≤ (S : ℝ≥0∞) := le_of_not_gt hs
      have hBound := hCω ⟨hRu, hr⟩
      calc
        F m ω ≤ w x + N m ω + max (EC m ω) 0 + Contact m ω := hBound
        _ ≤ w x + N m ω + max (Err m ω) 0 + Contact m ω := by
          rw [hMax m ω]; dsimp [Err]
          linarith [le_max_right (ES m ω) (0 : ℝ)]
  · have heq : (fun m => ∫ ω, max (Err m ω) 0 ∂P) =
        (fun m => (∫ ω, max (ES m ω) 0 ∂P) + (∫ ω, max (EC m ω) 0 ∂P)) := by
      funext m
      have hf :
          (fun ω => max (Err m ω) 0) =
          (fun ω => max (ES m ω) 0 + max (EC m ω) 0) := by
        funext ω; rw [hMax m ω]
      rw [hf]
      exact integral_add (hIS m) (hIC m)
    rw [heq]
    simpa using hLS.add hLC
