-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.sourceBVStrictlySubcriticalTailV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T11:37:57.872914+00:00
-- url     : https://prove2.me/submissions/3336f55a-d21d-4924-a99b-082b33ff0b44

import Definitions.hex_b6.hex_d9.Def_Kyprianou_Ch08_Exercise83And810Drift_v3
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Topology.Order.OrderClosed
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Theorems.hex_ce.hex_63.Thm_Kyprianou_Ch08_StageB_positiveSourceTripletSlopeV1
import Theorems.hex_55.hex_8a.Thm_Kyprianou_Ch08_StageB_sourceBVNormalizedTailV1

open MeasureTheory ProbabilityTheory Filter Set Topology Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal
set_option autoImplicit false

private theorem monotone_tail {K : ℝ → ℝ} (hK : Measurable K) (hK₀ : ∀ x, 0 ≤ K x)
    {b : ℝ} (hb : 0 ≤ b) (β : ℕ → ℝ) (hβ : Antitone β)
    (hβlim : Tendsto β atTop (nhds 0))
    (hi : ∀ n, IntegrableOn (fun x => Real.exp (-(β n * x)) * K x)
      (Ioi 0) volume)
    (hbound : ∀ n, (∫ x in Ioi (0 : ℝ), Real.exp (-(β n * x)) * K x) ≤ b) :
    IntegrableOn K (Ioi 0) volume ∧ (∫ x in Ioi (0 : ℝ), K x) ≤ b := by
  let μ : Measure ℝ := volume.restrict (Ioi (0 : ℝ))
  let F : ℕ → ℝ → ℝ≥0∞ :=
    fun n x => ENNReal.ofReal (Real.exp (-(β n * max x 0)) * K x)
  have hFm (n : ℕ) : Measurable (F n) := by
    fun_prop
  have hFmono : Monotone F := by
    intro n m hnm x
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_right _ (hK₀ x)
    apply Real.exp_le_exp.mpr
    exact neg_le_neg (mul_le_mul_of_nonneg_right (hβ hnm) (le_max_right x 0))
  have hFle (n : ℕ) (x : ℝ) : F n x ≤ ENNReal.ofReal (K x) := by
    apply ENNReal.ofReal_le_ofReal
    calc
      Real.exp (-(β n * max x 0)) * K x ≤ 1 * K x := by
        apply mul_le_mul_of_nonneg_right _ (hK₀ x)
        apply Real.exp_le_one_iff.mpr
        have hb₀ : 0 ≤ β n :=
          le_of_tendsto hβlim ((eventually_ge_atTop n).mono fun m hm => hβ hm)
        exact neg_nonpos.mpr (mul_nonneg hb₀ (le_max_right x 0))
      _ = K x := one_mul _
  have hFlim (x : ℝ) :
      Tendsto (fun n => F n x) atTop (nhds (ENNReal.ofReal (K x))) := by
    have hm := (hβlim.mul_const (max x 0)).neg
    have hreal := (Real.continuous_exp.continuousAt.tendsto.comp hm).mul_const (K x)
    simpa [F, Function.comp_def] using (ENNReal.continuous_ofReal.continuousAt.tendsto.comp hreal)
  have hFsup (x : ℝ) : (⨆ n, F n x) = ENNReal.ofReal (K x) :=
    iSup_eq_of_forall_le_of_tendsto (fun n => hFle n x) (hFlim x)
  have hFeq (n : ℕ) : F n =ᵐ[μ] (fun x =>
      ENNReal.ofReal (Real.exp (-(β n * x)) * K x)) := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with x hx
    have hxp : 0 < x := hx
    simp [F, max_eq_left hxp.le]
  have hmass : (∫⁻ x, ENNReal.ofReal (K x) ∂μ) ≤ ENNReal.ofReal b := by
    calc
      (∫⁻ x, ENNReal.ofReal (K x) ∂μ) = ∫⁻ x, (⨆ n, F n x) ∂μ := by
        simp only [hFsup]
      _ = ⨆ n, ∫⁻ x, F n x ∂μ := lintegral_iSup hFm hFmono
      _ ≤ ENNReal.ofReal b := by
        refine iSup_le fun n => ?_
        rw [lintegral_congr_ae (hFeq n)]
        rw [← ofReal_integral_eq_lintegral_ofReal (hi n)
          (Filter.Eventually.of_forall fun x => mul_nonneg (Real.exp_pos _).le (hK₀ x))]
        exact ENNReal.ofReal_le_ofReal (hbound n)
  have hIfin : Integrable K μ := by
    refine ⟨hK.aestronglyMeasurable, ?_⟩
    unfold HasFiniteIntegral
    calc
      (∫⁻ x, ‖K x‖ₑ ∂μ) = ∫⁻ x, ENNReal.ofReal (K x) ∂μ := by
        apply lintegral_congr
        intro x
        rw [← ofReal_norm, Real.norm_of_nonneg (hK₀ x)]
      _ < ⊤ := lt_of_le_of_lt hmass ENNReal.ofReal_lt_top
  refine ⟨hIfin, ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff hb).mp
  rw [ofReal_integral_eq_lintegral_ofReal hIfin (Filter.Eventually.of_forall hK₀)]
  exact hmass

private theorem discount_integrals_force_gap
    (ψ K : ℝ → ℝ) (m d : ℝ) (hm : 0 < m)
    (hK : Measurable K) (hK₀ : ∀ y, 0 ≤ K y)
    (hSlope : Tendsto (fun β => ψ β / β) (𝓝[>] 0) (𝓝 m))
    (hLap : ∀ β, 0 < β →
      IntegrableOn (fun y => Real.exp (-(β * y)) * K y) (Ioi 0) ∧
      ψ β / β = d - ∫ y in Ioi (0 : ℝ), Real.exp (-(β * y)) * K y) :
    IntegrableOn K (Ioi 0) ∧
      0 < d ∧ d⁻¹ * (∫ y in Ioi (0 : ℝ), K y) < 1 := by
  have hEv : ∀ᶠ β in 𝓝[>] (0 : ℝ), m / 2 < ψ β / β :=
    hSlope.eventually (Ioi_mem_nhds (half_lt_self hm))
  rw [eventually_nhdsWithin_iff] at hEv
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1 hEv
  let β := fun n : ℕ => (r/2) * (1 / ((n : ℝ) + 1))
  have hβpos (n : ℕ) : 0 < β n := by dsimp [β]; positivity
  have hβmono : Antitone β := by
    intro n k hnk
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_left zero_le_one (by positivity)
    exact add_le_add (Nat.cast_le.mpr hnk) le_rfl
  have hβlim : Tendsto β atTop (𝓝 0) := by
    simpa [β] using
      (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (r / 2)
  have hβr (n : ℕ) : β n < r := by
    have hfrac : 1 / ((n : ℝ) + 1) ≤ 1 := by
      apply (div_le_iff₀ (by positivity)).mpr
      have hn : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
      linarith
    calc
      β n ≤ r / 2 * 1 := mul_le_mul_of_nonneg_left hfrac (by positivity)
      _ < r := by linarith
  have hbound (n : ℕ) :
      (∫ y in Ioi (0 : ℝ), Real.exp (-(β n * y)) * K y) ≤ d - m / 2 := by
    have hbn : β n ∈ Metric.ball 0 r := by
      simpa [Metric.mem_ball, Real.dist_eq, abs_of_pos (hβpos n)] using hβr n
    have h := hball (β n) hbn (hβpos n)
    rw [(hLap (β n) (hβpos n)).2] at h
    linarith
  have hb_nonneg : 0 ≤ d - m / 2 := le_trans (integral_nonneg
    (fun y => mul_nonneg (Real.exp_nonneg _) (hK₀ y))) (hbound 0)
  have h := monotone_tail hK hK₀ hb_nonneg β hβmono hβlim (fun n => (hLap _ (hβpos n)).1) hbound
  have hd : 0 < d := by linarith
  refine ⟨h.1, hd, ?_⟩
  rw [← div_eq_inv_mul]
  apply (div_lt_iff₀ hd).2
  linarith [h.2]

theorem solution
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (D : SpectrallyNegativeModel Ω P)
    (hBV : HasBoundedVariationTriplet D.gaussianCoefficient D.triplet.levyMeasure)
    (hup : DriftsToPositiveInfinity P D.X) :
    let d := bvDrift (-D.triplet.drift) D.triplet.levyMeasure
    let K := descendingJumpTail D.triplet.levyMeasure
    IntegrableOn K (Ioi 0) volume ∧ 0 < d ∧
      d⁻¹ * (∫ y in Ioi (0 : ℝ), K y ∂volume) < 1 := by
  obtain ⟨m, hm, hSlope⟩ := positiveSourceTripletSlopeV1 Ω P D hup
  let K := descendingJumpTail D.triplet.levyMeasure
  have hmK : Measurable K := by
    apply Measurable.ennreal_toReal
    apply Antitone.measurable
    intro a b hab
    exact measure_mono (Iio_subset_Iio (neg_le_neg hab))
  exact discount_integrals_force_gap
    (tripletLaplace (-D.triplet.drift) D.gaussianCoefficient D.triplet.levyMeasure) K
      m (bvDrift (-D.triplet.drift) D.triplet.levyMeasure)
      hm hmK (fun _ => ENNReal.toReal_nonneg) hSlope
      (sourceBVNormalizedTailV1 Ω P D hBV)

