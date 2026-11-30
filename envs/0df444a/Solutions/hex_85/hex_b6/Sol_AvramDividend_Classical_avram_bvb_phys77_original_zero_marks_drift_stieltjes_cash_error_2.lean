-- Prove2me | solution 2 for AvramDividend.Classical.avram_bvb_phys77_original_zero_marks_drift_stieltjes_cash_error
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-14T13:02:11.579205+00:00
-- url     : https://prove2.me/submissions/7d8d9150-bc6d-428a-9be2-8104106ede01
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_ed.hex_06.Thm_AvramDividend_Classical_avram_bvb22_original_zero_marks_survival_contact_compensator_cash
import Theorems.hex_b0.hex_91.Thm_AvramDividend_Classical_avram_bvb22_original_zero_marks_ruin_contact_compensator_cash
import Theorems.hex_09.hex_74.Thm_AvramDividend_Classical_avram_bvb_phys79_original_zero_marks_stopped_marked_jump_compensator
import Theorems.hex_58.hex_92.Thm_AvramDividend_Classical_avram_bva20_original_BV_uniform_R_cell_sum_zero
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open Classical MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing) (hBV : X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C) (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0) (hw_smooth : ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C) (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t → (t : ℝ≥0∞) < ruinTime X x D ω → 0 ≤ w (riskProcess X x D t ω)) (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) → rightLimit D t ω - D t ω ≤ w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω))) (T : ℝ) (hT : 0 < T) (u : ℕ → ℕ → ℝ≥0) (hgrid : ∀ n, u n 0 = 0 ∧
      ((u n (n + 1) : ℝ) = T - T / ((n : ℝ) + 2))) (hmono : ∀ n i, i < n + 1 → u n i ≤ u n (i + 1))
    (huniform : ∀ n i, (u n i : ℝ) = T * (i : ℝ) / ((n : ℝ) + 2)) (B : ℕ → Ω → ℝ) (hB : ∀ n ω,
      let Z : ℕ → ℝ := fun i => Function.leftLim (fun t : ℝ≥0 => x + X.X t ω - rightLimit D t ω) (u n i)
      B n ω =
        (∑ i ∈ Finset.range (n + 1), if (u n i : ℝ≥0∞) < ruinTime X x D ω ∧ 0 < Z i ∧ ENNReal.ofReal (Z i) < C then
            Real.exp (-(q * (u n i : ℝ))) * (X.generator w (Z i) - q * w (Z i)) * ((u n (i + 1) : ℝ) - (u n i : ℝ))
          else 0) + (let J : ℝ≥0 → ℝ := fun t => ∑' v : ℝ≥0, if 0 < v ∧ v ≤ t then
            Function.leftLim (fun z : ℝ≥0 => X.X z ω) v - X.X v ω
          else 0
         let R : ℝ≥0 → ℝ := fun t => ((t : ℝ) * X.drift - X.X t ω) - J t
         ∑ i ∈ Finset.range (n + 1), (if (u n i : ℝ≥0∞) < ruinTime X x D ω ∧ 0 < Z i ∧ ENNReal.ofReal (Z i) < C then
             Real.exp (-(q * (u n i : ℝ))) * deriv w (Z i)
           else 0) * (R (u n i) - R (u n (i + 1))))) (hAllB : ∀ᵐ ω ∂P, ∀ n : ℕ, B n ω ≤ 0) (hPre : ∀ᵐ ω ∂P, ∀ n i, Function.leftLim
        (fun t : ℝ≥0 => x + X.X t ω - rightLimit D t ω) (u n (i + 1)) =
      riskProcess X x D (u n (i + 1)) ω) (hFinite : C ≠ ⊤) (hActivity : X.ν (Iio (0 : ℝ)) < ⊤) :
    let δ : ℕ → ℝ := fun n => T / ((n : ℝ) + 2)
    let S : ℝ≥0 := ⟨T, le_of_lt hT⟩
    let F : ℕ → Ω → ℝ := fun n ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio (T - δ n),
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal + (if (S : ℝ≥0∞) < ruinTime X x D ω then
        Real.exp (-(q * T)) * w (riskProcess X x D S ω) else 0)
    let U : ℝ≥0 → Ω → ℝ := fun t ω => Function.leftLim (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t
    let H : ℕ → (ℝ≥0 × Ω) × ℝ → ℝ := fun n p => if 0 < p.1.1 ∧ (p.1.1 : ℝ) < T - δ n ∧ (p.1.1 : ℝ≥0∞) ≤ ruinTime X x D p.1.2 ∧
         0 ≤ U p.1.1 p.1.2 ∧ ENNReal.ofReal (U p.1.1 p.1.2) ≤ C ∧ p.2 < 0 then Real.exp (-(q * (p.1.1 : ℝ))) *
          (w (U p.1.1 p.1.2 + p.2) - w (U p.1.1 p.1.2)) else 0
    let NX : Ω → Measure (ℝ≥0 × ℝ) := fun ω => ((Measure.count.restrict {t : ℝ≥0 | 0 < t ∧ X.X t ω -
        Function.leftLim (fun s : ℝ≥0 => X.X s ω) t ≠ 0}).map (fun t : ℝ≥0 => (t, X.X t ω -
          Function.leftLim (fun s : ℝ≥0 => X.X s ω) t)))
    let M : ℕ → Ω → ℝ := fun n ω => (∫ p, H n ((p.1, ω), p.2) ∂(NX ω)) - (∫ t, ∫ z, H n ((t, ω), z) ∂(X.ν.restrict (Iio (0 : ℝ)))
          ∂(((volume : Measure ℝ).restrict (Icc 0 T)).map Real.toNNReal))
    let E : ℕ → Ω → ℝ := fun n ω => F n ω - (w x + (M n ω + B n ω))
    ∀ᵐ ω ∂P, (∀ t : ℝ≥0, t ≤ S → X.X t ω = (t : ℝ) * X.drift) → (NX ω) (Ioc (0 : ℝ≥0) S ×ˢ Iio (0 : ℝ)) = 0 →
      Tendsto (fun n => if ruinTime X x D ω = 0 then 0 else max (E n ω) 0) atTop (𝓝 0)  := by
  intro δ S F U H NX M E
  let G : ℕ → Ω → ℝ := fun n ω =>
    let Z : ℕ → ℝ := fun i => Function.leftLim (fun t : ℝ≥0 => x + X.X t ω - rightLimit D t ω) (u n i)
    (∑ i ∈ Finset.range (n + 1), if (u n i : ℝ≥0∞) < ruinTime X x D ω ∧ 0 < Z i ∧ ENNReal.ofReal (Z i) < C then
          Real.exp (-(q * (u n i : ℝ))) * (X.generator w (Z i) - q * w (Z i)) * ((u n (i + 1) : ℝ) - (u n i : ℝ))
        else 0)
  let K : ℕ → Ω → ℝ := fun n ω => (∫ t, ∫ z, H n ((t, ω), z) ∂(X.ν.restrict (Iio (0 : ℝ)))
      ∂(((volume : Measure ℝ).restrict (Icc 0 T)).map Real.toNNReal))
  let W : ℕ → ℕ → Ω → ℝ := fun n i ω =>
    let Z := Function.leftLim (fun t : ℝ≥0 => x + X.X t ω - rightLimit D t ω) (u n i)
    if (u n i : ℝ≥0∞) < ruinTime X x D ω ∧
        0 < Z ∧ ENNReal.ofReal Z < C then Real.exp (-(q * (u n i : ℝ))) * deriv w Z else 0
  have hδ : ∀ n, 0 ≤ δ n := by
    intro n; dsimp [δ]; positivity
  have hs := avram_bvb22_original_zero_marks_survival_contact_compensator_cash X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth
      hw_gen hw_grad x hx hxc D hD hw_nonneg hjump T hT u hgrid hmono huniform B hB hAllB hPre hFinite hActivity
  have hr := avram_bvb22_original_zero_marks_ruin_contact_compensator_cash X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth
      hw_gen hw_grad x hx hxc D hD hw_nonneg hjump T hT u hgrid hmono huniform B hB hAllB hPre hFinite hActivity
  have hres := avram_bva20_original_BV_uniform_R_cell_sum_zero X hX hBV u W
  filter_upwards [hs, hr, hres] with ω hsω hrω hresω
  intro hDrift hMarks
  have hM : ∀ n, M n ω = -K n ω := by
    intro n
    have hm := avram_bvb_phys79_original_zero_marks_stopped_marked_jump_compensator X x D ω S δ hδ C q w U
        (show (NX ω) (Ioc 0 S ×ˢ Iio (0 : ℝ)) = 0 from hMarks)
    have hST : (S : ℝ) = T := rfl
    simpa only [M, K, H, NX, hST] using hm n
  have hB' : ∀ n, B n ω = G n ω := by
    intro n
    have hh := hB n ω
    have hm : (let J : ℝ≥0 → ℝ := fun t => ∑' v : ℝ≥0, if 0 < v ∧ v ≤ t then Function.leftLim (fun z : ℝ≥0 => X.X z ω) v - X.X v ω
          else 0
        let R : ℝ≥0 → ℝ := fun t => ((t : ℝ) * X.drift - X.X t ω) - J t
        ∑ i ∈ Finset.range (n + 1), W n i ω * (R (u n i) - R (u n (i + 1)))) = 0 := by
      exact hresω n
    dsimp only [W] at hm
    simpa only [G, hm, add_zero] using hh
  have hEq : ∀ n, E n ω = F n ω - (w x + ((-K n ω) + G n ω)) := by
    intro n; simp only [E, hM n, hB' n]
  simp_rw [hEq]
  by_cases hSurvive : (S : ℝ≥0∞) < ruinTime X x D ω
  · exact hsω hDrift hMarks hSurvive
  · exact hrω hDrift hMarks hSurvive
