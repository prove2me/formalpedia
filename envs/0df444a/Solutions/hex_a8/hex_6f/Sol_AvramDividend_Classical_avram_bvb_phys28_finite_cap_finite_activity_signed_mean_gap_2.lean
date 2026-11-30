-- Prove2me | solution 2 for AvramDividend.Classical.avram_bvb_phys28_finite_cap_finite_activity_signed_mean_gap
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-10T12:12:48.082338+00:00
-- url     : https://prove2.me/submissions/55bf3f4d-1beb-4c2a-b249-fd7aa86976c5
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Probability.Process.Filtration
import Theorems.hex_63.hex_bc.Thm_AvramDividend_Classical_avram_p3_comp8_original_canonical_strict_prefix_integrable
import Theorems.hex_ac.hex_1b.Thm_AvramDividend_Classical_avram_bv_finite734_original_uniform_full_B_L1
import Theorems.hex_8e.hex_6c.Thm_AvramDividend_Classical_avram_bv_phys23_finite_cap_finite_activity_original_cell_contact
import Theorems.hex_f6.hex_5a.Thm_AvramDividend_Classical_avram_bv_strict6_two_scale_centered_positive_error_diagonal
import Theorems.hex_39.hex_08.Thm_AvramDividend_Classical_avram_p3_comp8_centred_pathwise_error_vanishing_mean_gap
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
set_option pp.explicit true
set_option pp.fullNames true
set_option pp.universes true

open Classical MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw_cont : ContinuousOn w (Ici 0)) (hw0 : 0 ≤ w 0)
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 1 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (T : ℝ) (hT : 0 < T)
    (u : ℕ → ℕ → ℝ≥0)
    (hgrid : ∀ n, u n 0 = 0 ∧
      ((u n (n + 1) : ℝ) = T - T / ((n : ℝ) + 2)))
    (hmono : ∀ n i, i < n + 1 → u n i ≤ u n (i + 1))
    (huniform : ∀ n i, (u n i : ℝ) = T * (i : ℝ) / ((n : ℝ) + 2))
    (B : ℕ → Ω → ℝ)
    (hB : ∀ n ω,
      let Z : ℕ → ℝ := fun i => Function.leftLim
        (fun t : ℝ≥0 => x + X.X t ω - rightLimit D t ω) (u n i)
      B n ω =
        (∑ i ∈ Finset.range (n + 1),
          if (u n i : ℝ≥0∞) < ruinTime X x D ω ∧
              0 < Z i ∧ ENNReal.ofReal (Z i) < C then
            Real.exp (-(q * (u n i : ℝ))) *
              (X.generator w (Z i) - q * w (Z i)) *
              ((u n (i + 1) : ℝ) - (u n i : ℝ))
          else 0) +
        (let J : ℝ≥0 → ℝ := fun t =>
          ∑' v : ℝ≥0, if 0 < v ∧ v ≤ t then
            Function.leftLim (fun z : ℝ≥0 => X.X z ω) v - X.X v ω
          else 0
         let R : ℝ≥0 → ℝ := fun t =>
           ((t : ℝ) * X.drift - X.X t ω) - J t
         ∑ i ∈ Finset.range (n + 1),
           (if (u n i : ℝ≥0∞) < ruinTime X x D ω ∧
               0 < Z i ∧ ENNReal.ofReal (Z i) < C then
             Real.exp (-(q * (u n i : ℝ))) * deriv w (Z i)
           else 0) * (R (u n i) - R (u n (i + 1)))))
    (hAllB : ∀ᵐ ω ∂P, ∀ n : ℕ, B n ω ≤ 0)
    (hPre : ∀ᵐ ω ∂P, ∀ n i,
      Function.leftLim
        (fun t : ℝ≥0 => x + X.X t ω - rightLimit D t ω)
        (u n (i + 1)) =
      riskProcess X x D (u n (i + 1)) ω)
    (hFinite : C ≠ ⊤)
    (hActivity : X.ν (Iio (0 : ℝ)) < ⊤) :
    let δ : ℕ → ℝ := fun n => T / ((n : ℝ) + 2)
    let S : ℝ≥0 := ⟨T, le_of_lt hT⟩
    let F : ℕ → Ω → ℝ := fun n ω =>
      (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio (T - δ n),
        ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal +
        (if (S : ℝ≥0∞) < ruinTime X x D ω then
          Real.exp (-(q * T)) * w (riskProcess X x D S ω)
        else 0)
    Tendsto (fun n => max
      ((∫ ω, F n ω ∂P) - ((∫ ω, B n ω ∂P) + w x)) 0)
      atTop (𝓝 (0 : ℝ)) := by
  let δ : ℕ → ℝ := fun n => T / ((n : ℝ) + 2)
  let S : ℝ≥0 := ⟨T, le_of_lt hT⟩
  let F : ℕ → Ω → ℝ := fun n ω =>
    (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iio (T - δ n),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal +
    (if (S : ℝ≥0∞) < ruinTime X x D ω then
      Real.exp (-(q * T)) * w (riskProcess X x D S ω) else 0)
  change Tendsto
    (fun n => max ((∫ ω, F n ω ∂P) -
      ((∫ ω, B n ω ∂P) + w x)) 0) atTop (𝓝 (0 : ℝ))
  have hFI : ∀ n, Integrable (F n) P := by
    simpa only [F, δ, S] using
      (avram_p3_comp8_original_canonical_strict_prefix_integrable
        X hBV x C D hD w hw_cont hw_neg q hq T hT hw_nonneg)
  have hBI : ∀ n, Integrable (B n) P := by
    intro n
    change Integrable (fun ω => B n ω) P
    simp_rw [hB n]
    exact avram_bv_finite734_original_uniform_full_B_L1
      X hX hBV q hq w C hC hFinite hw_cont hw0 hw_neg hw_smooth
      hw_gen hw_grad x hx hxc D hD hw_nonneg hjump hActivity
      T hT u hgrid hmono huniform n
  obtain ⟨M, EC, ET, η, hηpos, hηzero, hM, hECI, hETI, hBudget, hApprox⟩ :=
    avram_bv_phys23_finite_cap_finite_activity_original_cell_contact X hX hBV q hq w C hC hw_cont hw0 hw_neg hw_smooth
      hw_gen hw_grad x hx hxc D hD hw_nonneg hjump T hT
      u hgrid hmono huniform B hB hAllB hPre hActivity
  let Err : ℕ → ℕ → Ω → ℝ := fun n k ω => max (EC n k ω) 0 + max (ET n k ω) 0
  have hpos (n k : ℕ) (ω : Ω) : 0 ≤ Err n k ω := by positivity
  have hErrI : ∀ n k, Integrable (fun ω => max (Err n k ω) 0) P := by
    intro n k
    have heq : (fun ω => max (Err n k ω) 0) =
        (fun ω => max (EC n k ω) 0 + max (ET n k ω) 0) := by
      funext ω; exact max_eq_left (hpos n k ω)
    rw [heq]
    exact (hECI n k).add (hETI n k)
  have hApprox' : ∀ n (ε : ℝ), 0 < ε →
      ∃ k : ℕ, (∫ ω, max (Err n k ω) 0 ∂P) ≤ η n + ε ∧
        (∀ᵐ ω ∂P, F n ω ≤ w x + (M n k ω + B n ω) +
          max (Err n k ω) 0) := by
    intro n ε hε
    obtain ⟨k, hk⟩ := hApprox n ε hε
    refine ⟨k, ?_, ?_⟩
    · calc
        (∫ ω, max (Err n k ω) 0 ∂P) =
            (∫ ω, max (EC n k ω) 0 + max (ET n k ω) 0 ∂P) := by
          congr 1
          funext ω; exact max_eq_left (hpos n k ω)
        _ = (∫ ω, max (EC n k ω) 0 ∂P) +
            (∫ ω, max (ET n k ω) 0 ∂P) := by
          exact integral_add (hECI n k) (hETI n k)
        _ ≤ η n + ε := hk
    · filter_upwards [hBudget n k] with ω hw
      simpa only [F, δ, S, Err, max_eq_left (hpos n k ω), add_assoc] using hw
  obtain ⟨M', Err', hM', hErrI', hErrZero, hPath'⟩ :=
    avram_bv_strict6_two_scale_centered_positive_error_diagonal
      P F B (w x) M Err η hηpos hηzero hM hErrI hApprox'
  letI : IsProbabilityMeasure P := X.isProbability
  have hGap := avram_p3_comp8_centred_pathwise_error_vanishing_mean_gap
    P F B M' Err' (w x) hFI hBI (fun n => (hM' n).1)
    (fun n => (hM' n).2) hErrI' hPath' hErrZero
  convert hGap using 1
  ext n; congr 1; ring

