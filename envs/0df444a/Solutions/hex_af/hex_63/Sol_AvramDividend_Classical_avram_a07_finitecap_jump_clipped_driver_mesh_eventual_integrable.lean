-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_finitecap_jump_clipped_driver_mesh_eventual_integrable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:35:19.164978+00:00
-- url     : https://prove2.me/submissions/ea23e113-0917-4931-90a2-871909d0d062

import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.MeasurableSpace.Defs
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_37.hex_c1.Thm_AvramDividend_Classical_avram_p4_d_dividend_original_finite_cap_linear_extension_exponential_envelope_exists
import Theorems.hex_0e.hex_05.Thm_AvramDividend_Classical_avram_wave6_04b_cap_extension_measurable_of_zero_negative
import Theorems.hex_86.hex_ee.Thm_AvramDividend_Classical_avram_gledger75_original_stopped_levy_and_rightDividend_joint_measurable
import Theorems.hex_06.hex_43.Thm_AvramDividend_Classical_avram_wave6_06_original_ruin_piecewise_book_postpayment_terminal_measurable
import Theorems.hex_71.hex_6b.Thm_AvramDividend_Classical_dividendStrategy_path_nonneg
import Theorems.hex_8a.hex_ab.Thm_AvramDividend_Classical_avram_ga_a35_original_dividend_rightLimit_nonnegative
import Theorems.hex_d1.hex_2a.Thm_AvramDividend_Classical_avram_wave6_06_original_rightcont_stopping_nnreal_real_measurable
import Theorems.hex_b9.hex_18.Thm_AvramDividend_Classical_avram_p4_f_assembly_original_bounded_stop_discounted_exp_integrable_any_q

open MeasureTheory Set AvramDividend.Classical
open scoped NNReal ENNReal

noncomputable section
open Filter

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hν : X.ν ≠ 0) (q : ℝ) (hq : 0 < q)
    (w : ℝ → ℝ) (C : ℝ≥0∞) (hC : 0 < C)
    (hw0 : 0 ≤ w 0) (hw_cont : ContinuousOn w (Ici 0))
    (hw_neg : ∀ y < 0, w y = 0)
    (hw_smooth : ContDiffOn ℝ 2 w {y : ℝ | 0 < y ∧ ENNReal.ofReal y < C})
    (hw_gen : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C →
      X.GeneratorIntegrable w y ∧ X.generator w y - q * w y ≤ 0)
    (hw_grad : ∀ y : ℝ, 0 < y → ENNReal.ofReal y < C → 1 ≤ deriv w y)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (hw_nonneg : ∀ ω (t : ℝ≥0), 0 < t →
      (t : ℝ≥0∞) < ruinTime X x D ω →
      0 ≤ w (riskProcess X x D t ω))
    (hjump : ∀ ω (t : ℝ≥0),
      (t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω) →
      rightLimit D t ω - D t ω ≤
        w (riskProcess X x D t ω) -
          w (riskProcess X x D t ω - (rightLimit D t ω - D t ω)))
    (n : ℕ) (hn : 0 < n) (τ : Ω → ℝ≥0)
    (hτeq : ∀ ω, τ ω = (min (ruinTime X x D ω) (n : ℝ≥0∞)).toNNReal)
    (hτmeas : Measurable (fun ω => (τ ω : ℝ)))
    (hτstop : IsStoppingTime 𝓕.rightCont (fun ω => (τ ω : WithTop ℝ≥0)))
    (hFinite : C ≠ ⊤) :
  let V : ℝ → ℝ := fun z => if z ≤ C.toReal then w z else w C.toReal + (z - C.toReal)
  let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
  let dPaid : ℝ≥0 → Ω → ℝ := fun t ω =>
    if t = 0 ∨ (t : ℝ≥0∞) < ruinTime X x D ω then rightLimit D t ω else D t ω
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => x + X.X t ω - dPaid t ω
  let Δ : ℕ → ℝ≥0 := fun m => (n : ℝ≥0) / ((m : ℝ≥0) + 1)
  let g : ℕ → ℕ → Ω → ℝ≥0 := fun m i ω => min ((i : ℝ≥0) * Δ m) (τ ω)
  let cell : ℝ≥0 → ℝ≥0 → Ω → ℝ := fun s t ω =>
    (E t - E s) * V (Y t ω) +
      E s * (V (x + X.X t ω - dPaid s ω) - V (Y s ω))
  let Source : ℕ → Ω → ℝ := fun m ω => ∑ i ∈ Finset.range (m + 1),
    cell (g m i ω) (g m (i + 1) ω) ω
  ∃ N : ℕ, ∀ m : ℕ, N ≤ m → Integrable (Source m) P := by 

  classical
  intro V E dPaid Y Δ g cell Source
  refine ⟨0, ?_⟩
  intro m hm
  have hDstrat : IsDividendStrategy 𝓕 D := hD.1.1
  have hVfinite : C ≠ ⊤ → ∀ z : ℝ, V z =
      if z ≤ C.toReal then w z else w C.toReal + (z - C.toReal) := by
    intro _ z
    rfl
  have hVmeas := avram_wave6_04b_cap_extension_measurable_of_zero_negative
    w V C hw_cont hw_neg (fun h => (hFinite h).elim) hVfinite
  obtain ⟨K, hK, henv⟩ :=
    avram_p4_d_dividend_original_finite_cap_linear_extension_exponential_envelope_exists
      C hFinite w V hw_cont hw_neg hVfinite
  have hτbound (ω : Ω) : τ ω ≤ (n : ℝ≥0) := by
    rw [hτeq ω]
    have h := min_le_right (ruinTime X x D ω) (n : ℝ≥0∞)
    have hf : (n : ℝ≥0∞) ≠ ⊤ := by simp
    simpa using ENNReal.toNNReal_mono hf h
  have hstop (i : ℕ) : IsStoppingTime 𝓕.rightCont
      (fun ω => (g m i ω : WithTop ℝ≥0)) := by
    have hs := hτstop.min_const ((i : ℝ≥0) * Δ m)
    convert hs using 1
    funext ω
    simp [g, min_comm]
  have hgmeas (i : ℕ) : Measurable (fun ω => (g m i ω : ℝ)) :=
    avram_wave6_06_original_rightcont_stopping_nnreal_real_measurable _ (hstop i)
  have hObs := avram_gledger75_original_stopped_levy_and_rightDividend_joint_measurable
    X hX D hDstrat τ hτstop (Δ m)
  have hXmeas (i : ℕ) : Measurable (fun ω => X.X (g m i ω) ω) := (hObs i).1
  have hPaidMeas (i : ℕ) : Measurable (fun ω => dPaid (g m i ω) ω) := by
    let W : Ω → ℝ := fun ω =>
      if g m i ω = 0 ∨ (g m i ω : ℝ≥0∞) < ruinTime X x D ω
      then x + X.X (g m i ω) ω - rightLimit D (g m i ω) ω
      else riskProcess X x D (g m i ω) ω
    have hW := avram_wave6_06_original_ruin_piecewise_book_postpayment_terminal_measurable
      X x D hDstrat (g m i) (hstop i) W (by intro ω; rfl)
    have heq : (fun ω => dPaid (g m i ω) ω) =
        (fun ω => x + X.X (g m i ω) ω - W ω) := by
      funext ω
      simp only [dPaid, W, riskProcess]
      split_ifs <;> ring
    rw [heq]
    exact (measurable_const.add (hXmeas i)).sub hW
  have hPaidNonneg (i : ℕ) (ω : Ω) : 0 ≤ dPaid (g m i ω) ω := by
    dsimp [dPaid]
    split_ifs
    · exact avram_ga_a35_original_dividend_rightLimit_nonnegative D hDstrat _ _
    · exact dividendStrategy_path_nonneg D hDstrat _ _
  let A (i j : ℕ) (ω : Ω) := V (x + X.X (g m j ω) ω - dPaid (g m i ω) ω)
  have hAm (i j : ℕ) : Measurable (A i j) :=
    hVmeas.comp ((measurable_const.add (hXmeas j)).sub (hPaidMeas i))
  have hA (i j : ℕ) : Integrable (A i j) P := by
    have hb (ω : Ω) : g m j ω ≤ (n : ℝ≥0) :=
      (min_le_right _ _).trans (hτbound ω)
    have hExp : Integrable (fun ω => Real.exp (X.X (g m j ω) ω)) P := by
      simpa using avram_p4_f_assembly_original_bounded_stop_discounted_exp_integrable_any_q
        X 1 (by norm_num) 0 (g m j) (hgmeas j) (hstop j) (n : ℝ≥0) hb
    apply (hExp.const_mul (K * Real.exp x)).mono' (hAm i j).aestronglyMeasurable
    filter_upwards with ω
    calc
      ‖A i j ω‖ ≤ K * Real.exp (x + X.X (g m j ω) ω - dPaid (g m i ω) ω) := henv _
      _ ≤ K * Real.exp (x + X.X (g m j ω) ω) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (sub_le_self _ (hPaidNonneg i ω))) hK
      _ = (K * Real.exp x) * Real.exp (X.X (g m j ω) ω) := by rw [Real.exp_add]; ring
  let e (i : ℕ) (ω : Ω) := E (g m i ω)
  have he (i : ℕ) : Measurable (e i) :=
    Real.measurable_exp.comp ((measurable_const.mul (hgmeas i)).neg)
  have heb (i : ℕ) (ω : Ω) : 0 ≤ e i ω ∧ e i ω ≤ 1 :=
    ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg hq.le (NNReal.coe_nonneg _)))⟩
  have hCI (i : ℕ) : Integrable (fun ω =>
      (e (i+1) ω - e i ω) * A (i+1) (i+1) ω +
      e i ω * (A i (i+1) ω - A i i ω)) P := by
    have hM := (((he (i+1)).sub (he i)).mul (hAm (i+1) (i+1))).add
      ((he i).mul ((hAm i (i+1)).sub (hAm i i)))
    apply (((hA (i+1) (i+1)).norm.add (hA i (i+1)).norm).add (hA i i).norm).mono'
      hM.aestronglyMeasurable
    filter_upwards with ω
    have h1 : ‖e (i+1) ω - e i ω‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [(heb i ω).1, (heb i ω).2, (heb (i+1) ω).1, (heb (i+1) ω).2]
    have h2 : ‖e i ω‖ ≤ 1 := by
      rw [Real.norm_eq_abs, abs_of_nonneg (heb i ω).1]
      exact (heb i ω).2
    calc
      _ ≤ ‖(e (i+1) ω - e i ω) * A (i+1) (i+1) ω‖ +
          ‖e i ω * (A i (i+1) ω - A i i ω)‖ := norm_add_le _ _
      _ ≤ ‖A (i+1) (i+1) ω‖ + ‖A i (i+1) ω - A i i ω‖ := by
        rw [norm_mul, norm_mul]
        exact add_le_add (by simpa using mul_le_mul_of_nonneg_right h1 (norm_nonneg (A (i+1) (i+1) ω)))
          (by simpa using mul_le_mul_of_nonneg_right h2 (norm_nonneg (A i (i+1) ω - A i i ω)))
      _ ≤ _ := by
        have h := norm_sub_le (A i (i+1) ω) (A i i ω)
        change ‖A (i+1) (i+1) ω‖ + ‖A i (i+1) ω - A i i ω‖ ≤
          ‖A (i+1) (i+1) ω‖ + ‖A i (i+1) ω‖ + ‖A i i ω‖
        linarith
  simpa only [Source, cell, Y, A, e] using
    (integrable_finsetSum (Finset.range (m+1)) (fun i _ => hCI i))
