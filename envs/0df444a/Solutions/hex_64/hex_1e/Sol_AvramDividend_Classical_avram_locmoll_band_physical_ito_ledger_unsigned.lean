-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_band_physical_ito_ledger_unsigned
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T23:34:07.378522+00:00
-- url     : https://prove2.me/submissions/6a4b98e7-9058-4367-9ddb-3fb44644bf4b

import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Mathlib
import Theorems.hex_2e.hex_d6.Thm_AvramDividend_Classical_avram_gledger74_measurable_original_clipped_NNReal_clock_to_real
import Theorems.hex_86.hex_ee.Thm_AvramDividend_Classical_avram_gledger75_original_stopped_levy_and_rightDividend_joint_measurable
import Theorems.hex_eb.hex_15.Thm_AvramDividend_Classical_avram_locmoll_band_capped_source_generator_expectation_limit_unsigned
import Theorems.hex_66.hex_34.Thm_AvramDividend_Classical_avram_locmoll_band_cash_real_discount_integral
import Theorems.hex_41.hex_5d.Thm_AvramDividend_Classical_avram_locmoll_band_clipped_grid_unique
import Theorems.hex_d5.hex_ee.Thm_AvramDividend_Classical_avram_locmoll_band_clock_le_ruin
import Theorems.hex_a5.hex_fe.Thm_AvramDividend_Classical_avram_locmoll_band_eligible_measure_mass_le_cash
import Theorems.hex_0f.hex_a8.Thm_AvramDividend_Classical_avram_locmoll_band_eligible_prepost
import Theorems.hex_6c.hex_b1.Thm_AvramDividend_Classical_avram_locmoll_band_generator_residual_continuous
import Theorems.hex_20.hex_c6.Thm_AvramDividend_Classical_avram_locmoll_band_grid_dividend_limit_unsigned
import Theorems.hex_ff.hex_d7.Thm_AvramDividend_Classical_avram_locmoll_band_left_limit_cap
import Theorems.hex_f1.hex_bb.Thm_AvramDividend_Classical_avram_locmoll_band_prepayment_upper
import Theorems.hex_e3.hex_38.Thm_AvramDividend_Classical_avram_locmoll_band_secant_atom_product
import Theorems.hex_93.hex_91.Thm_AvramDividend_Classical_avram_locmoll_band_secant_atomic_integral
import Theorems.hex_63.hex_a7.Thm_AvramDividend_Classical_avram_locmoll_band_secant_diffuse_integral
import Theorems.hex_e5.hex_18.Thm_AvramDividend_Classical_avram_locmoll_band_secant_integrable
import Theorems.hex_4e.hex_36.Thm_AvramDividend_Classical_avram_locmoll_band_secant_mean_value
import Theorems.hex_cd.hex_18.Thm_AvramDividend_Classical_avram_locmoll_band_source_limit_of_dividend
import Theorems.hex_40.hex_b7.Thm_AvramDividend_Classical_avram_locmoll_band_source_row_bound
import Theorems.hex_db.hex_cd.Thm_AvramDividend_Classical_avram_locmoll_band_uniform_grid_properties
import Theorems.hex_b5.hex_d9.Thm_AvramDividend_Classical_avram_locmoll_band_zero_drop_measurable
import Theorems.hex_a4.hex_4e.Thm_AvramDividend_Classical_avram_locmoll_cadlag_no_upward_fine_cells
import Theorems.hex_03.hex_f1.Thm_AvramDividend_Classical_avram_locmoll_capped_test_global_bounds
import Theorems.hex_4a.hex_76.Thm_AvramDividend_Classical_avram_p2_34dbea70_uniform_time_mesh_width_tendsto_zero
import Theorems.hex_09.hex_e1.Thm_AvramDividend_Classical_avram_p2_a_zero_rate_original_cadlag_regular_all_times
import Theorems.hex_a3.hex_a9.Thm_AvramDividend_Classical_avram_p4_d_dividend_original_paymentTimes_measurableSet
import Theorems.hex_d6.hex_32.Thm_AvramDividend_Classical_avram_p4_e_localise_preruin_postpayment_nonnegative
import Theorems.hex_e9.hex_5f.Thm_AvramDividend_Classical_avram_wave4_04a_actual_levy_jumpmark_nonpositive
import Theorems.hex_e9.hex_2e.Thm_AvramDividend_Classical_avram_wave6_06_actual_ruin_stopped_random_grid_four_event_endpoint
import Theorems.hex_29.hex_83.Thm_AvramDividend_Classical_avram_wave6_06_original_ruin_grid_two_component_limit_assembles_ito
import Theorems.hex_06.hex_43.Thm_AvramDividend_Classical_avram_wave6_06_original_ruin_piecewise_book_postpayment_terminal_measurable
import Theorems.hex_3d.hex_ec.Thm_AvramDividend_Classical_avram_wave6_08_original_bounded_random_clock_full_stieltjes_cash_integrable
import Theorems.hex_d8.hex_a9.Thm_AvramDividend_Classical_avram_wave7_17_original_finite_clock_predictable_left_reserve_jointly_measurable
import Theorems.hex_95.hex_3f.Thm_AvramDividend_Classical_dividendStrategy_le_rightLimit
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false
private theorem unsigned_source_pathwise_limit
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    let Cash : Ω → ℝ := (fun ω : Ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal)
    let Term : Ω → ℝ := fun ω => Real.exp (-(q * (θ ω : ℝ))) *
      g (if θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω then
        x + X.X (θ ω) ω - rightLimit D (θ ω) ω
        else riskProcess X x D (θ ω) ω)
    let J : Ω → ℝ≥0 → ℝ := fun ω s =>
      if s ≤ θ ω ∧ (s = 0 ∨ (s : ℝ≥0∞) < ruinTime X x D ω) then
        Real.exp (-(q * (s : ℝ))) *
          ((rightLimit D s ω - D s ω) +
            g (x + X.X s ω - rightLimit D s ω) - g (riskProcess X x D s ω))
      else 0
    let Diff : Ω → ℝ := fun ω =>
      ∫ t in (paymentTimes (ruinTime X x D ω) ∩ Ioc (0 : ℝ) (θ ω : ℝ)),
        Real.exp (-(q * t)) *
          (1 - deriv g (Function.leftLim
            (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal))
        ∂((dividendMeasure D ω).restrict
          {t : ℝ | rightLimit D t.toNNReal ω = D t.toNNReal ω})
    let L : Ω → ℝ := fun ω => Term ω + Cash ω - g x - (Diff ω + ∑' s : ℝ≥0, J ω s)
    let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)
    let k : ℕ → ℕ := fun n => m n + 1
    let Source : ℕ → Ω → ℝ := fun n ω =>
      let v : ℕ → ℝ≥0 := fun i => min (u n i) (θ ω)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      let Z : ℕ → ℝ := fun i => x + X.X (v (i + 1)) ω - rightLimit D (v i) ω
      ∑ i ∈ Finset.range (k n),
        ((E (v (i + 1)) - E (v i)) * g (Y (v i)) +
          E (v (i + 1)) * (g (Z i) - g (Y (v i))))
    ∀ᵐ ω ∂P, Tendsto (fun n => Source n ω) atTop (𝓝 (L ω)) := by 
  dsimp only
  have hd := avram_locmoll_band_grid_dividend_limit_unsigned X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss m hm
  obtain ⟨hmono,hzero,hend⟩ := avram_locmoll_band_uniform_grid_properties T.toNNReal m
  have hRuin := avram_locmoll_band_clock_le_ruin X x D hD.1.1 δ R hδ θ hprefix
  filter_upwards [hd] with ω hdiv
  apply avram_locmoll_band_source_limit_of_dividend _ _ _ _ _ _ ?_ hdiv.2
  apply Filter.Eventually.of_forall
  intro n
  have hc : θ ω ≤ (fun i : ℕ => (i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)) (m n+1) := by
    rw [show (fun i : ℕ => (i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)) (m n+1) =
      T.toNNReal from hend n]
    exact hθle ω
  have he := avram_wave6_06_actual_ruin_stopped_random_grid_four_event_endpoint
    X x q D hD.1.1 g ω θ (hRuin ω) _ (hmono n) (hzero n) (m n+1) hc
  dsimp only at he ⊢
  linarith only [he]

private theorem unsigned_clock_cash_integrable
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let Cash : Ω → ℝ := (fun ω : Ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal)
    Integrable Cash P := by 
  dsimp only
  apply avram_wave6_08_original_bounded_random_clock_full_stieltjes_cash_integrable
    X x C D hD q θ T.toNNReal
  · have hm := avram_gledger74_measurable_original_clipped_NNReal_clock_to_real θ hstop.measurable' T.toNNReal
    have he : (fun ω => ((min T.toNNReal (θ ω) : ℝ≥0) : ℝ)) = (fun ω => (θ ω : ℝ)) := by
      funext ω
      rw [min_eq_right (hθle ω)]
    rw [he] at hm
    exact hm
  · exact hθle

private theorem unsigned_clock_terminal_integrable
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let Term : Ω → ℝ := fun ω => Real.exp (-(q * (θ ω : ℝ))) *
      g (if θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω then
        x + X.X (θ ω) ω - rightLimit D (θ ω) ω
        else riskProcess X x D (θ ω) ω)
    Integrable Term P := by 
  classical
  dsimp only
  let W : Ω → ℝ := fun ω => if θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω
      then x + X.X (θ ω) ω - rightLimit D (θ ω) ω
      else riskProcess X x D (θ ω) ω
  haveI : IsProbabilityMeasure P := X.isProbability
  have hW : Measurable W := avram_wave6_06_original_ruin_piecewise_book_postpayment_terminal_measurable X x D hD.1.1 θ hstop W (fun _ => rfl)
  have hθ : Measurable (fun ω => (θ ω : ℝ)) := by
    convert avram_gledger74_measurable_original_clipped_NNReal_clock_to_real θ hstop.measurable' T.toNNReal using 1
    funext ω
    rw [min_eq_right (hθle ω)]
  have hE : Measurable (fun ω => Real.exp (-(q * (θ ω : ℝ)))) :=
    Real.continuous_exp.measurable.comp ((measurable_const.mul hθ).neg)
  obtain ⟨K,hK⟩ := (isCompact_Icc.image hg.continuous.norm : IsCompact ((fun z : ℝ => ‖g z‖) '' Icc 0 R)).bddAbove
  have hWR : ∀ ω, W ω ≤ R := by
    intro ω
    dsimp [W]
    split
    · rename_i he
      exact (avram_locmoll_band_eligible_prepost X x C D hD δ R hxR θ hprefix ω (θ ω) le_rfl he).2.2
    · exact avram_locmoll_band_prepayment_upper X x C D hD δ R hxR θ hprefix ω (θ ω) le_rfl
  change Integrable (fun ω => Real.exp (-(q * (θ ω : ℝ))) * g (W ω)) P
  apply Integrable.of_bound (hE.mul (hg.continuous.measurable.comp hW)).aestronglyMeasurable (max K 0)
  apply Filter.Eventually.of_forall
  intro ω
  change ‖Real.exp (-(q * (θ ω : ℝ))) * g (W ω)‖ ≤ max K 0
  rw [norm_mul,Real.norm_eq_abs (Real.exp _),abs_of_pos (Real.exp_pos _)]
  have hExp : Real.exp (-(q * (θ ω : ℝ))) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq.le (θ ω).2))
  have hb : ‖g (W ω)‖ ≤ max K 0 := by
    by_cases hn : W ω ≤ 0
    · rw [hZero _ hn,norm_zero]
      exact le_max_right _ _
    · exact (hK ⟨W ω,⟨le_of_not_ge hn,hWR ω⟩,rfl⟩).trans (le_max_left _ _)
  exact (mul_le_mul hExp hb (norm_nonneg _) (by norm_num)).trans (by simp)

private theorem unsigned_dividend_secant_integral_exact
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ)
    (m : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    let J : Ω → ℝ≥0 → ℝ := fun ω s =>
      if s ≤ θ ω ∧ (s = 0 ∨ (s : ℝ≥0∞) < ruinTime X x D ω) then
        Real.exp (-(q * (s : ℝ))) *
          ((rightLimit D s ω - D s ω) +
            g (x + X.X s ω - rightLimit D s ω) - g (riskProcess X x D s ω))
      else 0
    let Diff : Ω → ℝ := fun ω =>
      ∫ t in (paymentTimes (ruinTime X x D ω) ∩ Ioc (0 : ℝ) (θ ω : ℝ)),
        Real.exp (-(q * t)) *
          (1 - deriv g (Function.leftLim
            (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal))
        ∂((dividendMeasure D ω).restrict
          {t : ℝ | rightLimit D t.toNNReal ω = D t.toNNReal ω})
    let Q : ℝ → ℝ → ℝ := fun a b => if a = b then deriv g a else (g a - g b) / (a - b)
    ∀ ω,
      let μ := (dividendMeasure D ω).restrict
        (paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ))
      (∫ t, Real.exp (-(q * t)) *
        (1 - Q (riskProcess X x D t.toNNReal ω)
          (x + X.X t.toNNReal ω - rightLimit D t.toNNReal ω)) ∂μ) =
        Diff ω + ∑' s : ℝ≥0, J ω s := by 
  dsimp only
  intro ω
  let S : Set ℝ := paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ)
  let U : Set ℝ := {t : ℝ | rightLimit D t.toNNReal ω = D t.toNNReal ω}
  let μ := (dividendMeasure D ω).restrict S
  have hU : MeasurableSet U := avram_locmoll_band_zero_drop_measurable D hD.1.1 ω
  have hf := avram_locmoll_band_secant_integrable X x q D hD.1.1 ω (θ ω)
    g hg R hq.le (avram_locmoll_band_eligible_prepost X x C D hD δ R hxR θ hprefix ω)
  have hsplit := integral_add_compl hU hf
  have hdiff := avram_locmoll_band_secant_diffuse_integral X x q D hD.1.1 ω (θ ω) g
  have hatom := avram_locmoll_band_secant_atomic_integral X x q D hD.1.1 ω (θ ω) g hg hf
    (avram_locmoll_band_secant_atom_product X x q D hD.1.1 ω (θ ω) g)
  rw [← hsplit, hdiff, hatom]

private theorem unsigned_signed_secant_cash_bound
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let Cash : Ω → ℝ := (fun ω : Ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal)
    let J : Ω → ℝ≥0 → ℝ := fun ω s =>
      if s ≤ θ ω ∧ (s = 0 ∨ (s : ℝ≥0∞) < ruinTime X x D ω) then
        Real.exp (-(q * (s : ℝ))) *
          ((rightLimit D s ω - D s ω) +
            g (x + X.X s ω - rightLimit D s ω) - g (riskProcess X x D s ω))
      else 0
    let Diff : Ω → ℝ := fun ω =>
      ∫ t in (paymentTimes (ruinTime X x D ω) ∩ Ioc (0 : ℝ) (θ ω : ℝ)),
        Real.exp (-(q * t)) *
          (1 - deriv g (Function.leftLim
            (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal))
        ∂((dividendMeasure D ω).restrict
          {t : ℝ | rightLimit D t.toNNReal ω = D t.toNNReal ω})
    ∃ K : ℝ, 0 ≤ K ∧ ∀ ω, ‖Diff ω + ∑' s : ℝ≥0, J ω s‖ ≤ K * Cash ω := by 
  intro Cash J Diff
  have hd : Continuous (deriv g) := hg.continuous_deriv (by norm_num)
  obtain ⟨K,hK⟩ := (isCompact_Icc.image hd.norm : IsCompact ((fun z : ℝ => ‖deriv g z‖) '' Icc 0 R)).bddAbove
  refine ⟨1+max K 0,by positivity,?_⟩
  intro ω
  let S : Set ℝ := paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ)
  let μ := (dividendMeasure D ω).restrict S
  let E : ℝ → ℝ := fun t => Real.exp (-(q*t))
  let A : ℝ → ℝ := fun t => riskProcess X x D t.toNNReal ω
  let B : ℝ → ℝ := fun t => x + X.X t.toNNReal ω - rightLimit D t.toNNReal ω
  let Q : ℝ → ℝ → ℝ := fun a b => if a = b then deriv g a else (g a - g b) / (a-b)
  let F : ℝ → ℝ := fun t => E t * (1-Q (A t) (B t))
  have hband := avram_locmoll_band_eligible_prepost X x C D hD δ R hxR θ hprefix ω
  have hF : Integrable F μ := avram_locmoll_band_secant_integrable X x q D hD.1.1 ω (θ ω) g hg R hq.le hband
  obtain ⟨hE,hCash⟩ := avram_locmoll_band_cash_real_discount_integral X x q hq.le D hD.1.1 ω (θ ω)
  have hEq := unsigned_dividend_secant_integral_exact X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss id tendsto_id ω
  change (∫ t, F t ∂μ) = Diff ω + ∑' s : ℝ≥0, J ω s at hEq
  have hS : MeasurableSet S := (avram_p4_d_dividend_original_paymentTimes_measurableSet _).inter measurableSet_Iic
  have hdom : ∀ᵐ t ∂μ, ‖F t‖ ≤ (1+max K 0)*E t := by
    filter_upwards [ae_restrict_mem hS] with t ht
    have ht0 : 0 ≤ t := ht.1.1
    have htc : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht0
    have hs : t.toNNReal ≤ θ ω := NNReal.coe_le_coe.mp (by rw [htc]; exact ht.2)
    have he : t.toNNReal = 0 ∨ (t.toNNReal : ℝ≥0∞) < ruinTime X x D ω := by
      rcases ht.1.2 with h | h
      · left; simp [h]
      · right; rwa [← ENNReal.ofReal_coe_nnreal,htc]
    obtain ⟨ha,hb⟩ := hband t.toNNReal hs he
    have hBA : B t ≤ A t := by
      have h := dividendStrategy_le_rightLimit D hD.1.1 ω t.toNNReal
      change x + X.X t.toNNReal ω - rightLimit D t.toNNReal ω ≤ x + X.X t.toNNReal ω - D t.toNNReal ω
      linarith
    obtain ⟨z,hz,hzQ⟩ := avram_locmoll_band_secant_mean_value g hg (A t) (B t) hBA
    have hzR : z ∈ Icc 0 R := ⟨hb.1.trans hz.1,hz.2.trans ha.2⟩
    have hn : |deriv g z| ≤ max K 0 := (hK ⟨z,hzR,rfl⟩).trans (le_max_left _ _)
    change deriv g z = Q (A t) (B t) at hzQ
    change ‖E t * (1-Q (A t) (B t))‖ ≤ _
    rw [← hzQ,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.exp_pos _),mul_comm (1+max K 0)]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    have hh := abs_sub_le (1 : ℝ) 0 (deriv g z)
    simp at hh
    linarith
  rw [← hEq]
  calc
    _ ≤ ∫ t, ‖F t‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ t, (1+max K 0)*E t ∂μ := integral_mono_ae hF.norm (hE.const_mul _) hdom
    _ = _ := by rw [integral_const_mul,hCash]

private theorem unsigned_source_L_integrable
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let Cash : Ω → ℝ := (fun ω : Ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal)
    let G : Ω → ℝ := (fun ω : Ω => ∫ t in Ioc (0 : ℝ) (θ ω : ℝ),
      Real.exp (-(q * t)) *
        (X.generator g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal) -
          q * g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal)))
    let Term : Ω → ℝ := fun ω => Real.exp (-(q * (θ ω : ℝ))) *
      g (if θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω then
        x + X.X (θ ω) ω - rightLimit D (θ ω) ω
        else riskProcess X x D (θ ω) ω)
    let J : Ω → ℝ≥0 → ℝ := fun ω s =>
      if s ≤ θ ω ∧ (s = 0 ∨ (s : ℝ≥0∞) < ruinTime X x D ω) then
        Real.exp (-(q * (s : ℝ))) *
          ((rightLimit D s ω - D s ω) +
            g (x + X.X s ω - rightLimit D s ω) - g (riskProcess X x D s ω))
      else 0
    let Diff : Ω → ℝ := fun ω =>
      ∫ t in (paymentTimes (ruinTime X x D ω) ∩ Ioc (0 : ℝ) (θ ω : ℝ)),
        Real.exp (-(q * t)) *
          (1 - deriv g (Function.leftLim
            (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal))
        ∂((dividendMeasure D ω).restrict
          {t : ℝ | rightLimit D t.toNNReal ω = D t.toNNReal ω})
    let L : Ω → ℝ := fun ω => Term ω + Cash ω - g x - (Diff ω + ∑' s : ℝ≥0, J ω s)
    Integrable L P := by 
  intro Cash G Term J Diff L
  have hpath := unsigned_source_pathwise_limit X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss id tendsto_id
  let v : ℕ → ℕ → Ω → ℝ≥0 := fun n i ω => min ((i : ℝ≥0) * T.toNNReal / ((n : ℝ≥0)+1)) (θ ω)
  let E : ℕ → ℕ → Ω → ℝ := fun n i ω => Real.exp (-(q * (v n i ω : ℝ)))
  let Y : ℕ → ℕ → Ω → ℝ := fun n i ω => x + X.X (v n i ω) ω - rightLimit D (v n i ω) ω
  let Z : ℕ → ℕ → Ω → ℝ := fun n i ω => x + X.X (v n (i+1) ω) ω - rightLimit D (v n i ω) ω
  let S : ℕ → Ω → ℝ := fun n ω => ∑ i ∈ Finset.range (n+1),
    ((E n (i+1) ω - E n i ω) * g (Y n i ω) +
      E n (i+1) ω * (g (Z n i ω) - g (Y n i ω)))
  have hθtop : Measurable (fun ω => (θ ω : WithTop ℝ≥0)) := hstop.measurable'
  have hobs (n i : ℕ) : Measurable (fun ω => X.X (v n i ω) ω) ∧
      Measurable (fun ω => rightLimit D (v n i ω) ω) := by
    simpa only [v,mul_div_assoc] using avram_gledger75_original_stopped_levy_and_rightDividend_joint_measurable
      X hX D hD.1.1 θ hstop (T.toNNReal / ((n : ℝ≥0)+1)) i
  have hE (n i : ℕ) : Measurable (E n i) :=
    Real.measurable_exp.comp ((measurable_const.mul
      (avram_gledger74_measurable_original_clipped_NNReal_clock_to_real θ hθtop _)).neg)
  have hY (n i : ℕ) : Measurable (Y n i) := (measurable_const.add (hobs n i).1).sub (hobs n i).2
  have hZ (n i : ℕ) : Measurable (Z n i) := (measurable_const.add (hobs n (i+1)).1).sub (hobs n i).2
  have hS : ∀ n, AEStronglyMeasurable (S n) P := by
    intro n
    apply Measurable.aestronglyMeasurable
    exact Finset.measurable_sum _ (fun i _ =>
      (((hE n (i+1)).sub (hE n i)).mul (hg.continuous.measurable.comp (hY n i))).add
      ((hE n (i+1)).mul ((hg.continuous.measurable.comp (hZ n i)).sub (hg.continuous.measurable.comp (hY n i)))))
  have hLm : AEStronglyMeasurable L P := aestronglyMeasurable_of_tendsto_ae atTop hS hpath
  have hCash : Integrable Cash P := unsigned_clock_cash_integrable X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss
  have hTerm : Integrable Term P := unsigned_clock_terminal_integrable X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss
  haveI : IsProbabilityMeasure P := X.isProbability
  obtain ⟨K,hK,hbound⟩ := unsigned_signed_secant_cash_bound X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss
  let H : Ω → ℝ := fun ω => Diff ω + ∑' s : ℝ≥0, J ω s
  have hHm : AEStronglyMeasurable H P := by
    have hm := ((hTerm.aestronglyMeasurable.add hCash.aestronglyMeasurable).sub
      (aestronglyMeasurable_const (b := g x))).sub hLm
    apply hm.congr
    apply Filter.Eventually.of_forall
    intro ω
    dsimp [L,H]
    ring
  have hH : Integrable H P := (hCash.const_mul K).mono' hHm (Filter.Eventually.of_forall hbound)
  exact ((hTerm.add hCash).sub (integrable_const (g x))).sub hH

private theorem unsigned_source_G_integrable
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let G : Ω → ℝ := (fun ω : Ω => ∫ t in Ioc (0 : ℝ) (θ ω : ℝ),
      Real.exp (-(q * t)) *
        (X.generator g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal) -
          q * g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal)))
    Integrable G P := by 
  intro G
  classical
  haveI : IsProbabilityMeasure P := X.isProbability
  let f : ℝ → ℝ := fun y => X.generator g y - q * g y
  let clip : ℝ → ℝ := fun y => max δ (min R y)
  have hc : ∀ y, clip y ∈ Icc δ R := fun y =>
    ⟨le_max_left _ _,max_le (hδx.trans hxR).le (min_le_left _ _)⟩
  have hfc : ContinuousOn f (Icc δ R) :=
    avram_locmoll_band_generator_residual_continuous X g hg hZero δ R hδ (hδx.trans hxR) q
  have hfclip : Continuous (f ∘ clip) :=
    hfc.comp_continuous (continuous_const.max (continuous_const.min continuous_id)) hc
  obtain ⟨K,hK⟩ := (isCompact_Icc.image_of_continuousOn hfc.norm).bddAbove
  let U : Ω × ℝ → ℝ := fun p =>
    if p.2.toNNReal ≤ T.toNNReal then
      Function.leftLim (fun s : ℝ≥0 => x + X.X s p.1 - rightLimit D s p.1) p.2.toNNReal
    else 0
  have hU : Measurable U := (avram_wave7_17_original_finite_clock_predictable_left_reserve_jointly_measurable
    X x D hD.1.1 T.toNNReal).comp
      ((measurable_real_toNNReal.comp measurable_snd).prodMk measurable_fst)
  have hθm : Measurable (fun ω => (θ ω : ℝ)) := by
    convert avram_gledger74_measurable_original_clipped_NNReal_clock_to_real θ hstop.measurable' T.toNNReal using 1
    funext ω
    rw [min_eq_right (hθle ω)]
  let A : Set (Ω × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ (θ p.1 : ℝ)}
  have hA : MeasurableSet A := (measurableSet_lt measurable_const measurable_snd).inter
    (measurableSet_le measurable_snd (hθm.comp measurable_fst))
  let F : Ω × ℝ → ℝ := A.indicator (fun p => Real.exp (-(q*p.2)) * f (clip (U p)))
  have hF : Measurable F :=
    ((Real.measurable_exp.comp (measurable_const.mul measurable_snd).neg).mul
      (hfclip.measurable.comp hU)).indicator hA
  let μ : Measure ℝ := volume.restrict (Ioc 0 T)
  haveI : IsFiniteMeasure μ := ⟨by simp [μ,Real.volume_Ioc]⟩
  have hInt : Integrable F (P.prod μ) := by
    apply Integrable.of_bound hF.aestronglyMeasurable (max K 0)
    apply Filter.Eventually.of_forall
    intro p
    by_cases hp : p ∈ A
    · rw [show F p = Real.exp (-(q*p.2)) * f (clip (U p)) from indicator_of_mem hp _,
        norm_mul,Real.norm_eq_abs (Real.exp _),abs_of_pos (Real.exp_pos _)]
      have he : Real.exp (-(q*p.2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hq.le hp.1.le))
      have hb := (hK ⟨clip (U p),hc _,rfl⟩).trans (le_max_left K 0)
      exact (mul_le_mul he hb (norm_nonneg _) (by norm_num)).trans (by simp)
    · rw [show F p = 0 from indicator_of_notMem hp _,norm_zero]
      exact le_max_right _ _
  apply hInt.integral_prod_left.congr
  apply Filter.Eventually.of_forall
  intro ω
  have hθT : (θ ω : ℝ) ≤ T := by
    simpa only [Real.coe_toNNReal _ hT] using (NNReal.coe_le_coe.mpr (hθle ω))
  have hsub : Ioc (0 : ℝ) (θ ω : ℝ) ⊆ Ioc 0 T :=
    fun t ht => ⟨ht.1,ht.2.trans hθT⟩
  change (∫ t, (Ioc (0 : ℝ) (θ ω : ℝ)).indicator
    (fun t => Real.exp (-(q*t)) * f (clip (U (ω,t)))) t ∂μ) = G ω
  rw [integral_indicator measurableSet_Ioc,Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_left.mpr hsub]
  apply setIntegral_congr_fun measurableSet_Ioc
  intro t ht
  have htc : (t.toNNReal : ℝ) = t := Real.coe_toNNReal _ ht.1.le
  have htθ : t.toNNReal ≤ θ ω := NNReal.coe_le_coe.mp (by rw [htc]; exact ht.2)
  have ht0 : 0 < t.toNNReal := by exact_mod_cast (show (0 : ℝ) < (t.toNNReal : ℝ) by rw [htc]; exact ht.1)
  have hu := (avram_locmoll_band_left_limit_cap X x C D hD δ R θ hprefix ω t.toNNReal ht0 htθ).1
  simp only [U,if_pos (htθ.trans (hθle ω))]
  simp only [clip,min_eq_right hu.2,max_eq_right hu.1]
  rfl

private theorem unsigned_capped_source_pathwise_limit
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y) (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a → a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a → a - b ≤ g a - g b + δ) :
    let Cash : Ω → ℝ := (fun ω : Ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal)
    let Term : Ω → ℝ := fun ω => Real.exp (-(q * (θ ω : ℝ))) *
      g (if θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω then
        x + X.X (θ ω) ω - rightLimit D (θ ω) ω
        else riskProcess X x D (θ ω) ω)
    let J : Ω → ℝ≥0 → ℝ := fun ω s =>
      if s ≤ θ ω ∧ (s = 0 ∨ (s : ℝ≥0∞) < ruinTime X x D ω) then
        Real.exp (-(q * (s : ℝ))) *
          ((rightLimit D s ω - D s ω) +
            g (x + X.X s ω - rightLimit D s ω) - g (riskProcess X x D s ω))
      else 0
    let Diff : Ω → ℝ := fun ω =>
      ∫ t in (paymentTimes (ruinTime X x D ω) ∩ Ioc (0 : ℝ) (θ ω : ℝ)),
        Real.exp (-(q * t)) *
          (1 - deriv g (Function.leftLim
            (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal))
        ∂((dividendMeasure D ω).restrict
          {t : ℝ | rightLimit D t.toNNReal ω = D t.toNNReal ω})
    let L : Ω → ℝ := fun ω => Term ω + Cash ω - g x - (Diff ω + ∑' s : ℝ≥0, J ω s)
    let f : ℝ → ℝ := fun y => g (min y (R + 1))
    let Source : ℕ → Ω → ℝ := fun n ω =>
      let v : ℕ → ℝ≥0 := fun i => min ((i : ℝ≥0) * T.toNNReal / ((n : ℝ≥0) + 1)) (θ ω)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      let Z : ℕ → ℝ := fun i => x + X.X (v (i + 1)) ω - rightLimit D (v i) ω
      ∑ i ∈ Finset.range (n + 1),
        ((E (v (i + 1)) - E (v i)) * f (Y (v i)) +
          E (v (i + 1)) * (f (Z i) - f (Y (v i))))
    ∀ᵐ ω ∂P, Tendsto (fun n => Source n ω) atTop (𝓝 (L ω)) := by 
  dsimp only
  have hpath := unsigned_source_pathwise_limit X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss id tendsto_id
  filter_upwards [hpath] with ω hω
  let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0) * T.toNNReal / ((n : ℝ≥0)+1)
  let v : ℕ → ℕ → ℝ≥0 := fun n i => min (u n i) (θ ω)
  have hmono := (avram_locmoll_band_uniform_grid_properties T.toNNReal id).1
  have hv : ∀ n, Monotone (v n) := fun n i j hij => min_le_min (hmono n hij) le_rfl
  have hstep (n i : ℕ) : (u n (i+1) : ℝ) = (u n i : ℝ) +
      ((T.toNNReal : ℝ) / ((n : ℝ)+1)) := by
    dsimp [u]; push_cast; ring
  have hgap (n i : ℕ) : (v n (i+1) : ℝ) - (v n i : ℝ) ≤
      ((T.toNNReal : ℝ) / ((n : ℝ)+1)) := by
    change min (u n (i+1) : ℝ) (θ ω : ℝ) - min (u n i : ℝ) (θ ω : ℝ) ≤ _
    rw [hstep]
    have hn : 0 ≤ (T.toNNReal : ℝ)/((n : ℝ)+1) := by positivity
    simp only [min_def]
    split_ifs <;> linarith
  have hw : Tendsto (fun n : ℕ => ((T.toNNReal : ℝ)/((n : ℝ)+1))) atTop (𝓝 0) := by
    have h := NNReal.continuous_coe.continuousAt.tendsto.comp (avram_p2_34dbea70_uniform_time_mesh_width_tendsto_zero T.toNNReal)
    change Tendsto (fun n : ℕ => ((T.toNNReal / ((n : ℝ≥0)+1) : ℝ≥0) : ℝ)) atTop (𝓝 0) at h
    simpa only [NNReal.coe_div,NNReal.coe_add,NNReal.coe_natCast,NNReal.coe_one] using h
  have hwidth (is ns : ℕ → ℕ) (hns : Tendsto ns atTop atTop) :
      Tendsto (fun k => (v (ns k) (is k+1) : ℝ) - (v (ns k) (is k) : ℝ)) atTop (𝓝 0) :=
    squeeze_zero (fun k => sub_nonneg.mpr (NNReal.coe_le_coe.mpr (hv _ (Nat.le_succ _))))
      (fun k => hgap (ns k) (is k)) (hw.comp hns)
  obtain ⟨hL,hR⟩ := avram_p2_a_zero_rate_original_cadlag_regular_all_times X ω
  have hup := avram_locmoll_cadlag_no_upward_fine_cells (fun t => X.X t ω) (θ ω)
    v (fun n i => v n (i+1)) (fun n i => hv n (Nat.le_succ i))
    (fun n i => min_le_right _ _) hwidth (fun t _ => hL t) (fun t _ => hR t)
    (fun t ht _ => avram_wave4_04a_actual_levy_jumpmark_nonpositive X ω t ht) 1 one_pos
  apply hω.congr'
  filter_upwards [hup] with n hn
  apply Finset.sum_congr rfl
  intro i hi
  change ((Real.exp (-(q*(v n (i+1) : ℝ))) - Real.exp (-(q*(v n i : ℝ)))) * g (x + X.X (v n i) ω - rightLimit D (v n i) ω) + Real.exp (-(q*(v n (i+1) : ℝ))) * (g (x + X.X (v n (i+1)) ω - rightLimit D (v n i) ω) - g (x + X.X (v n i) ω - rightLimit D (v n i) ω))) = _
  by_cases he : v n i = v n (i+1)
  · change _ = (Real.exp (-(q*(v n (i+1) : ℝ))) - Real.exp (-(q*(v n i : ℝ)))) * g (min (x + X.X (v n i) ω - rightLimit D (v n i) ω) (R+1)) + Real.exp (-(q*(v n (i+1) : ℝ))) * (g (min (x + X.X (v n (i+1)) ω - rightLimit D (v n i) ω) (R+1)) - g (min (x + X.X (v n i) ω - rightLimit D (v n i) ω) (R+1)))
    simp only [← he,sub_self,zero_mul,mul_zero,add_zero]
  · have hlt : v n i < θ ω := (lt_of_le_of_ne (hv n (Nat.le_succ i)) he).trans_le (min_le_right _ _)
    have hy := (hprefix ω (v n i) hlt).2
    have hz : x + X.X (v n (i+1)) ω - rightLimit D (v n i) ω ≤ R+1 := by linarith [hn i]
    have hyy : x + X.X (v n i) ω - rightLimit D (v n i) ω ≤ R+1 := by linarith
    change _ = (Real.exp (-(q*(v n (i+1) : ℝ))) - Real.exp (-(q*(v n i : ℝ)))) *
      g (min (x + X.X (v n i) ω - rightLimit D (v n i) ω) (R+1)) +
      Real.exp (-(q*(v n (i+1) : ℝ))) *
        (g (min (x + X.X (v n (i+1)) ω - rightLimit D (v n i) ω) (R+1)) -
          g (min (x + X.X (v n i) ω - rightLimit D (v n i) ω) (R+1)))
    rw [min_eq_left hz,min_eq_left hyy]

private theorem unsigned_capped_source_integrable_envelope
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let Cash : Ω → ℝ := (fun ω : Ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal)
    let f : ℝ → ℝ := fun y => g (min y (R + 1))
    let Source : ℕ → Ω → ℝ := fun n ω =>
      let v : ℕ → ℝ≥0 := fun i => min ((i : ℝ≥0) * T.toNNReal / ((n : ℝ≥0) + 1)) (θ ω)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      let Z : ℕ → ℝ := fun i => x + X.X (v (i + 1)) ω - rightLimit D (v i) ω
      ∑ i ∈ Finset.range (n + 1),
        ((E (v (i + 1)) - E (v i)) * f (Y (v i)) +
          E (v (i + 1)) * (f (Z i) - f (Y (v i))))
    ∃ B : Ω → ℝ, Integrable B P ∧
      (∀ n, AEStronglyMeasurable (Source n) P) ∧
      (∀ n, ∀ᵐ ω ∂P, ‖Source n ω‖ ≤ B ω) := by 
  intro Cash f Source
  haveI : IsProbabilityMeasure P := X.isProbability
  obtain ⟨hf,M,K,hM,hK,hbound,hLip⟩ := avram_locmoll_capped_test_global_bounds g hg hZero (R+1) (by linarith)
  let v : ℕ → ℕ → Ω → ℝ≥0 := fun n i ω => min ((i : ℝ≥0)*T.toNNReal/((n : ℝ≥0)+1)) (θ ω)
  let E : ℕ → ℕ → Ω → ℝ := fun n i ω => Real.exp (-(q*(v n i ω : ℝ)))
  let Y : ℕ → ℕ → Ω → ℝ := fun n i ω => x+X.X (v n i ω) ω-rightLimit D (v n i ω) ω
  let Z : ℕ → ℕ → Ω → ℝ := fun n i ω => x+X.X (v n (i+1) ω) ω-rightLimit D (v n i ω) ω
  have hθtop : Measurable (fun ω => (θ ω : WithTop ℝ≥0)) := hstop.measurable'
  have hobs (n i : ℕ) : Measurable (fun ω => X.X (v n i ω) ω) ∧
      Measurable (fun ω => rightLimit D (v n i ω) ω) := by
    simpa only [v,mul_div_assoc] using avram_gledger75_original_stopped_levy_and_rightDividend_joint_measurable
      X hX D hD.1.1 θ hstop (T.toNNReal / ((n : ℝ≥0)+1)) i
  have hE (n i : ℕ) : Measurable (E n i) :=
    Real.measurable_exp.comp ((measurable_const.mul
      (avram_gledger74_measurable_original_clipped_NNReal_clock_to_real θ hθtop _)).neg)
  have hY (n i : ℕ) : Measurable (Y n i) := (measurable_const.add (hobs n i).1).sub (hobs n i).2
  have hZ (n i : ℕ) : Measurable (Z n i) := (measurable_const.add (hobs n (i+1)).1).sub (hobs n i).2
  have hfm : Measurable f := hf.measurable
  have hS : ∀ n, AEStronglyMeasurable (Source n) P := by
    intro n
    apply Measurable.aestronglyMeasurable
    exact Finset.measurable_sum _ (fun i _ =>
      (((hE n (i+1)).sub (hE n i)).mul (hfm.comp (hY n i))).add
      ((hE n (i+1)).mul ((hfm.comp (hZ n i)).sub (hfm.comp (hY n i)))))
  have hCash : Integrable Cash P := unsigned_clock_cash_integrable X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss
  refine ⟨fun ω => 2*M+(K*Real.exp (q*T))*Cash ω,
    (integrable_const _).add (hCash.const_mul _),hS,?_⟩
  intro n
  apply Filter.Eventually.of_forall
  intro ω
  obtain ⟨hm,hz,he⟩ := avram_locmoll_band_uniform_grid_properties T.toNNReal id
  have hv : Monotone (fun i => v n i ω) := fun i j hij => min_le_min (hm n hij) le_rfl
  have h0 : v n 0 ω = 0 := by simp [v]
  have hN : v n (n+1) ω = θ ω := by
    change min (((n+1 : ℕ) : ℝ≥0)*T.toNNReal/((n : ℝ≥0)+1)) (θ ω) = _
    rw [show (((n+1 : ℕ) : ℝ≥0)*T.toNNReal/((n : ℝ≥0)+1)) = T.toNNReal from he n,min_eq_right (hθle ω)]
  have hr := avram_locmoll_band_clock_le_ruin X x D hD.1.1 δ R hδ θ hprefix ω
  have hrow := avram_locmoll_band_source_row_bound X x q hq.le D hD.1.1 ω (θ ω) hr
    f M K hM hK hbound hLip (fun i => v n i ω) (n+1) hv h0 hN
    (avram_locmoll_band_clipped_grid_unique T.toNNReal (θ ω) (hθle ω) id n)
  have hθT : (θ ω : ℝ) ≤ T := by
    simpa only [Real.coe_toNNReal _ hT] using (NNReal.coe_le_coe.mpr (hθle ω))
  have hmass := avram_locmoll_band_eligible_measure_mass_le_cash X x q hq.le D hD.1.1 ω (θ ω) T hθT
  exact hrow.trans (by
    change _ ≤ 2*M+(K*Real.exp (q*T))*Cash ω
    rw [mul_assoc]
    exact add_le_add_right (mul_le_mul_of_nonneg_left hmass hK) _)

private theorem unsigned_capped_source_expectation_limit
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let Cash : Ω → ℝ := (fun ω : Ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal)
    let G : Ω → ℝ := (fun ω : Ω => ∫ t in Ioc (0 : ℝ) (θ ω : ℝ),
      Real.exp (-(q * t)) *
        (X.generator g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal) -
          q * g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal)))
    let Term : Ω → ℝ := fun ω => Real.exp (-(q * (θ ω : ℝ))) *
      g (if θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω then
        x + X.X (θ ω) ω - rightLimit D (θ ω) ω
        else riskProcess X x D (θ ω) ω)
    let J : Ω → ℝ≥0 → ℝ := fun ω s =>
      if s ≤ θ ω ∧ (s = 0 ∨ (s : ℝ≥0∞) < ruinTime X x D ω) then
        Real.exp (-(q * (s : ℝ))) *
          ((rightLimit D s ω - D s ω) +
            g (x + X.X s ω - rightLimit D s ω) - g (riskProcess X x D s ω))
      else 0
    let Diff : Ω → ℝ := fun ω =>
      ∫ t in (paymentTimes (ruinTime X x D ω) ∩ Ioc (0 : ℝ) (θ ω : ℝ)),
        Real.exp (-(q * t)) *
          (1 - deriv g (Function.leftLim
            (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal))
        ∂((dividendMeasure D ω).restrict
          {t : ℝ | rightLimit D t.toNNReal ω = D t.toNNReal ω})
    let L : Ω → ℝ := fun ω => Term ω + Cash ω - g x - (Diff ω + ∑' s : ℝ≥0, J ω s)
    let f : ℝ → ℝ := fun y => g (min y (R + 1))
    let Source : ℕ → Ω → ℝ := fun n ω =>
      let v : ℕ → ℝ≥0 := fun i => min ((i : ℝ≥0) * T.toNNReal / ((n : ℝ≥0) + 1)) (θ ω)
      let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
      let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
      let Z : ℕ → ℝ := fun i => x + X.X (v (i + 1)) ω - rightLimit D (v i) ω
      ∑ i ∈ Finset.range (n + 1),
        ((E (v (i + 1)) - E (v i)) * f (Y (v i)) +
          E (v (i + 1)) * (f (Z i) - f (Y (v i))))
    Tendsto (fun n => ∫ ω, Source n ω ∂P) atTop (𝓝 (∫ ω, L ω ∂P)) := by 
  dsimp only
  have hp := unsigned_capped_source_pathwise_limit X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss
  obtain ⟨B,hB,hm,hd⟩ := unsigned_capped_source_integrable_envelope X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss
  exact tendsto_integral_of_dominated_convergence B hm hB hd hp

private theorem unsigned_source_mean_identity
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let Cash : Ω → ℝ := (fun ω : Ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal)
    let G : Ω → ℝ := (fun ω : Ω => ∫ t in Ioc (0 : ℝ) (θ ω : ℝ),
      Real.exp (-(q * t)) *
        (X.generator g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal) -
          q * g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal)))
    let Term : Ω → ℝ := fun ω => Real.exp (-(q * (θ ω : ℝ))) *
      g (if θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω then
        x + X.X (θ ω) ω - rightLimit D (θ ω) ω
        else riskProcess X x D (θ ω) ω)
    let J : Ω → ℝ≥0 → ℝ := fun ω s =>
      if s ≤ θ ω ∧ (s = 0 ∨ (s : ℝ≥0∞) < ruinTime X x D ω) then
        Real.exp (-(q * (s : ℝ))) *
          ((rightLimit D s ω - D s ω) +
            g (x + X.X s ω - rightLimit D s ω) - g (riskProcess X x D s ω))
      else 0
    let Diff : Ω → ℝ := fun ω =>
      ∫ t in (paymentTimes (ruinTime X x D ω) ∩ Ioc (0 : ℝ) (θ ω : ℝ)),
        Real.exp (-(q * t)) *
          (1 - deriv g (Function.leftLim
            (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal))
        ∂((dividendMeasure D ω).restrict
          {t : ℝ | rightLimit D t.toNNReal ω = D t.toNNReal ω})
    let L : Ω → ℝ := fun ω => Term ω + Cash ω - g x - (Diff ω + ∑' s : ℝ≥0, J ω s)
    (∫ ω, L ω ∂P) = (∫ ω, G ω ∂P) := by 
  intro Cash G Term J Diff L
  have hL := unsigned_capped_source_expectation_limit X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss
  have hG := avram_locmoll_band_capped_source_generator_expectation_limit_unsigned X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss
  exact tendsto_nhds_unique hL hG

private theorem unsigned_source_centred_residual
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let Cash : Ω → ℝ := (fun ω : Ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal)
    let G : Ω → ℝ := (fun ω : Ω => ∫ t in Ioc (0 : ℝ) (θ ω : ℝ),
      Real.exp (-(q * t)) *
        (X.generator g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal) -
          q * g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal)))
    let Term : Ω → ℝ := fun ω => Real.exp (-(q * (θ ω : ℝ))) *
      g (if θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω then
        x + X.X (θ ω) ω - rightLimit D (θ ω) ω
        else riskProcess X x D (θ ω) ω)
    let J : Ω → ℝ≥0 → ℝ := fun ω s =>
      if s ≤ θ ω ∧ (s = 0 ∨ (s : ℝ≥0∞) < ruinTime X x D ω) then
        Real.exp (-(q * (s : ℝ))) *
          ((rightLimit D s ω - D s ω) +
            g (x + X.X s ω - rightLimit D s ω) - g (riskProcess X x D s ω))
      else 0
    let Diff : Ω → ℝ := fun ω =>
      ∫ t in (paymentTimes (ruinTime X x D ω) ∩ Ioc (0 : ℝ) (θ ω : ℝ)),
        Real.exp (-(q * t)) *
          (1 - deriv g (Function.leftLim
            (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal))
        ∂((dividendMeasure D ω).restrict
          {t : ℝ | rightLimit D t.toNNReal ω = D t.toNNReal ω})
    let L : Ω → ℝ := fun ω => Term ω + Cash ω - g x - (Diff ω + ∑' s : ℝ≥0, J ω s)
    let M : Ω → ℝ := fun ω => L ω - G ω
    Integrable M P ∧ (∫ ω, M ω ∂P) = 0 := by 
  dsimp only
  have hL := unsigned_source_L_integrable X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss
  have hG := unsigned_source_G_integrable X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss
  have he := unsigned_source_mean_identity X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss
  refine ⟨hL.sub hG,?_⟩
  rw [integral_sub hL hG,he,sub_self]

private theorem unsigned_grid_source_limit
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let Cash : Ω → ℝ := (fun ω : Ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal)
    let G : Ω → ℝ := (fun ω : Ω => ∫ t in Ioc (0 : ℝ) (θ ω : ℝ),
      Real.exp (-(q * t)) *
        (X.generator g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal) -
          q * g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal)))
    ∃ (m : ℕ → ℕ) (M : Ω → ℝ),
      Tendsto m atTop atTop ∧ Integrable M P ∧ (∫ ω, M ω ∂P) = 0 ∧
      let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)
      let k : ℕ → ℕ := fun n => m n + 1
      let Source : ℕ → Ω → ℝ := fun n ω =>
        let v : ℕ → ℝ≥0 := fun i => min (u n i) (θ ω)
        let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
        let Y : ℝ≥0 → ℝ := fun t => x + X.X t ω - rightLimit D t ω
        let Z : ℕ → ℝ := fun i => x + X.X (v (i + 1)) ω - rightLimit D (v i) ω
        ∑ i ∈ Finset.range (k n),
          ((E (v (i + 1)) - E (v i)) * g (Y (v i)) +
            E (v (i + 1)) * (g (Z i) - g (Y (v i))))
      ∀ᵐ ω ∂P, Tendsto (fun n => Source n ω) atTop (𝓝 (M ω + G ω)) := by 
  dsimp only
  let m : ℕ → ℕ := id
  have hm : Tendsto m atTop atTop := tendsto_id
  have hpath := unsigned_source_pathwise_limit X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss m hm
  have hmean := unsigned_source_centred_residual X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss
  dsimp only at hpath hmean
  refine ⟨m,_,hm,hmean.1,hmean.2,?_⟩
  filter_upwards [hpath] with ω h
  simpa only [sub_add_cancel] using h

private theorem unsigned_exact_ito_identity
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let Cash : Ω → ℝ := (fun ω : Ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal)
    let G : Ω → ℝ := (fun ω : Ω => ∫ t in Ioc (0 : ℝ) (θ ω : ℝ),
      Real.exp (-(q * t)) *
        (X.generator g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal) -
          q * g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal)))
    let Term : Ω → ℝ := fun ω => Real.exp (-(q * (θ ω : ℝ))) *
      g (if θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω then
        x + X.X (θ ω) ω - rightLimit D (θ ω) ω
        else riskProcess X x D (θ ω) ω)
    let J : Ω → ℝ≥0 → ℝ := fun ω s =>
      if s ≤ θ ω ∧ (s = 0 ∨ (s : ℝ≥0∞) < ruinTime X x D ω) then
        Real.exp (-(q * (s : ℝ))) *
          ((rightLimit D s ω - D s ω) +
            g (x + X.X s ω - rightLimit D s ω) - g (riskProcess X x D s ω))
      else 0
    let Diff : Ω → ℝ := fun ω =>
      ∫ t in (paymentTimes (ruinTime X x D ω) ∩ Ioc (0 : ℝ) (θ ω : ℝ)),
        Real.exp (-(q * t)) *
          (1 - deriv g (Function.leftLim
            (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal))
        ∂((dividendMeasure D ω).restrict
          {t : ℝ | rightLimit D t.toNNReal ω = D t.toNNReal ω})
    ∃ M : Ω → ℝ, Integrable M P ∧ (∫ ω, M ω ∂P) = 0 ∧
      ∀ᵐ ω ∂P, Summable (J ω) ∧
        Term ω + Cash ω = g x + M ω + G ω + Diff ω + ∑' s : ℝ≥0, J ω s := by 
  dsimp only
  obtain ⟨m, M, hm, hMI, hM0, hSourceLimit⟩ := unsigned_grid_source_limit X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss
  have hDividend := avram_locmoll_band_grid_dividend_limit_unsigned X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss m hm
  have hRuin := avram_locmoll_band_clock_le_ruin X x D hD.1.1 δ R hδ θ hprefix
  obtain ⟨hmono, hzero, hend⟩ := avram_locmoll_band_uniform_grid_properties T.toNNReal m
  let u : ℕ → ℕ → ℝ≥0 := fun n i => (i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)
  let k : ℕ → ℕ := fun n => m n + 1
  have hcover : ∀ ω, ∀ᶠ n in atTop, θ ω ≤ u n (k n) :=
    fun ω => Filter.Eventually.of_forall (fun n => by
      change θ ω ≤ (fun n i : ℕ => (i : ℝ≥0) * T.toNNReal / ((m n : ℝ≥0) + 1)) n (m n + 1)
      rw [hend n]
      exact hθle ω)
  have hDlimit := hDividend.mono (fun ω h => h.2)
  have he := avram_wave6_06_original_ruin_grid_two_component_limit_assembles_ito
    X x q D hD.1.1 g θ hRuin u k hmono hzero hcover _ _ M _ _ _ _
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) hSourceLimit hDlimit
  refine ⟨M, hMI, hM0, ?_⟩
  filter_upwards [he, hDividend] with ω he hd
  exact ⟨hd.1, by simpa only [add_assoc] using he⟩

private theorem unsigned_diffuse_sign
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let J : Ω → ℝ≥0 → ℝ := fun ω s =>
      if s ≤ θ ω ∧ (s = 0 ∨ (s : ℝ≥0∞) < ruinTime X x D ω) then
        Real.exp (-(q * (s : ℝ))) *
          ((rightLimit D s ω - D s ω) +
            g (x + X.X s ω - rightLimit D s ω) - g (riskProcess X x D s ω))
      else 0
    let Diff : Ω → ℝ := fun ω =>
      ∫ t in (paymentTimes (ruinTime X x D ω) ∩ Ioc (0 : ℝ) (θ ω : ℝ)),
        Real.exp (-(q * t)) *
          (1 - deriv g (Function.leftLim
            (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal))
        ∂((dividendMeasure D ω).restrict
          {t : ℝ | rightLimit D t.toNNReal ω = D t.toNNReal ω})
    ∀ ω, Diff ω ≤ 0 := by 
  dsimp only
  intro ω
  apply integral_nonpos_of_ae
  have hm : MeasurableSet (paymentTimes (ruinTime X x D ω) ∩ Ioc (0 : ℝ) (θ ω : ℝ)) := by
    unfold paymentTimes
    measurability
  filter_upwards [ae_restrict_mem hm] with t ht
  have hle : t.toNNReal ≤ θ ω := by
    simpa only [Real.toNNReal_coe] using Real.toNNReal_le_toNNReal ht.2.2
  have hp := avram_locmoll_band_left_limit_cap X x C D hD δ R θ hprefix ω
    t.toNNReal (Real.toNNReal_pos.mpr ht.2.1) hle
  exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hGrad _ hp.1.1))

private theorem unsigned_atom_endpoint_bound
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let J : Ω → ℝ≥0 → ℝ := fun ω s =>
      if s ≤ θ ω ∧ (s = 0 ∨ (s : ℝ≥0∞) < ruinTime X x D ω) then
        Real.exp (-(q * (s : ℝ))) *
          ((rightLimit D s ω - D s ω) +
            g (x + X.X s ω - rightLimit D s ω) - g (riskProcess X x D s ω))
      else 0
    ∀ ω s, J ω s ≤ if s = θ ω then δ else 0 := by 
  classical
  dsimp only
  intro ω s
  by_cases he : s ≤ θ ω ∧ (s = 0 ∨ (s : ℝ≥0∞) < ruinTime X x D ω)
  · rw [if_pos he]
    have hb := dividendStrategy_le_rightLimit D hD.1.1 ω s
    have hpos := avram_p4_e_localise_preruin_postpayment_nonnegative X x C D hD ω s he.2
    let a := riskProcess X x D s ω
    let b := x + X.X s ω - rightLimit D s ω
    have hab : b ≤ a := by
      change x + X.X s ω - rightLimit D s ω ≤ x + X.X s ω - D s ω
      linarith
    have hdiff : rightLimit D s ω - D s ω = a - b := by
      dsimp [a,b,riskProcess]; ring
    have hdisc : Real.exp (-(q * (s : ℝ))) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [hq.le, show 0 ≤ (s : ℝ) from s.2])
    by_cases hs : s = θ ω
    · rw [if_pos hs, hdiff]
      change Real.exp (-(q * (s : ℝ))) * (a - b + g b - g a) ≤ δ
      have h := hLoss a b hpos hab
      calc
        _ ≤ Real.exp (-(q * (s : ℝ))) * δ :=
          mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos _).le
        _ ≤ δ := by nlinarith [mul_nonneg hδ.le (sub_nonneg.mpr hdisc)]
    · rw [if_neg hs, hdiff]
      change Real.exp (-(q * (s : ℝ))) * (a - b + g b - g a) ≤ 0
      have h := hSec a b (hprefix ω s (lt_of_le_of_ne he.1 hs)).1 hab
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  · rw [if_neg he]
    split <;> linarith

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (q : ℝ) (hq : 0 < q)
    (C : ℝ≥0∞) (hC : 0 < C)
    (x : ℝ) (hx : 0 < x) (hxc : ENNReal.ofReal x ≤ C)
    (D : ℝ≥0 → Ω → ℝ) (hD : IsAdmissibleLe X x C D)
    (T : ℝ) (hT : 0 ≤ T)
    (δ R : ℝ) (hδ : 0 < δ) (hδx : δ < x) (hxR : x < R)
    (θ : Ω → ℝ≥0)
    (hθle : ∀ ω, θ ω ≤ T.toNNReal)
    (hprefix : ∀ ω t, t < θ ω →
      x + X.X t ω - rightLimit D t ω ∈ Icc δ R)
    (hstop : IsStoppingTime 𝓕.rightCont (fun ω => (θ ω : WithTop ℝ≥0)))
    (g : ℝ → ℝ) (hg : ContDiff ℝ 2 g)
    (hNonneg : ∀ y : ℝ, 0 ≤ g y)
    (hZero : ∀ y : ℝ, y ≤ 0 → g y = 0)
    (hGrad : ∀ y : ℝ, δ ≤ y → 1 ≤ deriv g y)
    (hSec : ∀ a b : ℝ, δ ≤ b → b ≤ a →
      a - b ≤ g a - g b)
    (hLoss : ∀ a b : ℝ, 0 ≤ b → b ≤ a →
      a - b ≤ g a - g b + δ) :
    let Cash : Ω → ℝ := (fun ω : Ω => (∫⁻ t in paymentTimes (ruinTime X x D ω) ∩ Iic (θ ω : ℝ),
      ENNReal.ofReal (Real.exp (-(q * t))) ∂(dividendMeasure D ω)).toReal)
    let G : Ω → ℝ := (fun ω : Ω => ∫ t in Ioc (0 : ℝ) (θ ω : ℝ),
      Real.exp (-(q * t)) *
        (X.generator g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal) -
          q * g (Function.leftLim
          (fun s : ℝ≥0 => x + X.X s ω - rightLimit D s ω) t.toNNReal)))
    let Term : Ω → ℝ := fun ω => Real.exp (-(q * (θ ω : ℝ))) *
      g (if θ ω = 0 ∨ (θ ω : ℝ≥0∞) < ruinTime X x D ω then
        x + X.X (θ ω) ω - rightLimit D (θ ω) ω
        else riskProcess X x D (θ ω) ω)
    Integrable Cash P ∧ Integrable Term P ∧ Integrable G P ∧
    ∃ M : Ω → ℝ, Integrable M P ∧ (∫ ω, M ω ∂P) = 0 ∧
      ∀ᵐ ω ∂P, Term ω + Cash ω ≤ g x + δ + M ω + G ω := by 
  classical
  dsimp only
  refine ⟨unsigned_clock_cash_integrable X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss,
    unsigned_clock_terminal_integrable X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss,
    unsigned_source_G_integrable X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss, ?_⟩
  obtain ⟨M, hMI, hM0, hEq⟩ := unsigned_exact_ito_identity X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss
  refine ⟨M, hMI, hM0, ?_⟩
  filter_upwards [hEq] with ω hw
  obtain ⟨hsum, he⟩ := hw
  have hDsign := unsigned_diffuse_sign X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss ω
  have hJsign := unsigned_atom_endpoint_bound X hX hBV q hq C hC x hx hxc D hD T hT δ R hδ hδx hxR θ hθle hprefix hstop g hg hNonneg hZero hGrad hSec hLoss ω
  have hsingle : Summable (fun s : ℝ≥0 => if s = θ ω then δ else 0) :=
    summable_of_ne_finset_zero (s := {θ ω}) (fun s hs => if_neg (by simpa using hs))
  have hbound := hsum.tsum_le_tsum hJsign hsingle
  have hsingle_sum : (∑' s : ℝ≥0, if s = θ ω then δ else 0) = δ :=
    (tsum_eq_single (θ ω) (fun s hs => if_neg hs)).trans (if_pos rfl)
  rw [hsingle_sum] at hbound
  linarith
