-- Prove2me | solution 1 for Noba2018.Periodic.main_results
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T17:37:15.413794+00:00
-- url     : https://prove2.me/submissions/e4d8cd51-325a-4bd7-bb6d-1ee5523bb706
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_a0.hex_ee.Thm_Noba2018_Periodic_clock_properties
import Theorems.hex_bd.hex_1d.Thm_Noba2018_Periodic_barrier_construction
import Theorems.hex_cf.hex_45.Thm_Noba2018_Periodic_two_sided_exit
import Theorems.hex_b6.hex_f4.Thm_Noba2018_Periodic_scale_preliminaries
import Theorems.hex_45.hex_3e.Thm_Noba2018_Periodic_resolvent
import Theorems.hex_a6.hex_8a.Thm_Noba2018_Periodic_lemma3_1
import Theorems.hex_f3.hex_46.Thm_Noba2018_Periodic_remark3_2
import Theorems.hex_84.hex_23.Thm_Noba2018_Periodic_classical_value
import Theorems.hex_a9.hex_cf.Thm_Noba2018_Periodic_lemma4_1
import Theorems.hex_15.hex_71.Thm_Noba2018_Periodic_lemma4_2
import Theorems.hex_cb.hex_b9.Thm_Noba2018_Periodic_h_identity
import Theorems.hex_98.hex_37.Thm_Noba2018_Periodic_proposition4_1
import Theorems.hex_30.hex_03.Thm_Noba2018_Periodic_remark4_2
import Theorems.hex_24.hex_89.Thm_Noba2018_Periodic_lemma5_1
import Theorems.hex_22.hex_b0.Thm_Noba2018_Periodic_lemma5_2
import Theorems.hex_a6.hex_b0.Thm_Noba2018_Periodic_lemma5_3
import Theorems.hex_1d.hex_5e.Thm_Noba2018_Periodic_lemma5_4
import Theorems.hex_46.hex_b1.Thm_Noba2018_Periodic_proposition5_1
import Theorems.hex_3a.hex_79.Thm_Noba2018_Periodic_lemma5_5
import Theorems.hex_af.hex_a9.Thm_Noba2018_Periodic_optimality
import Theorems.hex_3e.hex_51.Thm_Noba2018_Periodic_lemma6_1
import Theorems.hex_ce.hex_9f.Thm_Noba2018_Periodic_proposition6_1
import Theorems.hex_7e.hex_06.Thm_Noba2018_Periodic_observation_measurability
import Theorems.hex_79.hex_3f.Thm_Noba2018_Periodic_policy_measurability
import Theorems.hex_93.hex_96.Thm_Noba2018_Periodic_analytic_domain
import Theorems.hex_12.hex_45.Thm_Noba2018_Periodic_profile_regular_domain
import Theorems.hex_61.hex_56.Thm_Noba2018_Periodic_classical_candidate_generator
import Theorems.hex_a0.hex_7c.Thm_Noba2018_Periodic_periodic_classical_domination
import Theorems.hex_e6.hex_5b.Thm_Noba2018_Periodic_verification_finite_horizon
import Theorems.hex_51.hex_60.Thm_Noba2018_Periodic_resolvent_uniform_limit
import Theorems.hex_b3.hex_8e.Thm_Noba2018_Periodic_zero_classical_barrier_limit
import Theorems.hex_4e.hex_a1.Thm_Noba2018_Periodic_remark4_3
import Theorems.hex_03.hex_dc.Thm_Noba2018_Periodic_positive_drift_classical
import Theorems.hex_14.hex_52.Thm_Noba2018_Periodic_positive_drift_periodic
import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

open Noba2018.Periodic

theorem solution :
(∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (r : ℝ) (hr : 0 < r) (T : ℕ → Ω → ℝ≥0)
    (hT : IsObservationClock L r T),
    ((∀ n, HasLaw (fun ω => ((T (n+1) ω : ℝ)-(T n ω : ℝ)))
      (expMeasure r) P) ∧
    HasLaw (fun ω => (T 0 ω : ℝ)) (expMeasure r) P ∧
    (∀ᵐ ω ∂P, ∀ n, ContinuousAt (fun t : ℝ≥0 => L.X t ω) (T n ω)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T),
    (∀ x b : ℝ, 0 ≤ x → 0 ≤ b →
      IsPolicy L x T (barrierPayments L x b T) ∧
      (∀ ω n, barrierPayments L x b T n ω =
        max 0 (available L x T (barrierPayments L x b T) n ω-b)) ∧
      (∀ ω n, reserve L x T (barrierPayments L x b T) (T n ω) ω =
        min b (available L x T (barrierPayments L x b T) n ω)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V),
    (∀ a > 0, ∀ x ∈ Icc (0 : ℝ) a,
      twoSidedExitExpectationCorrected L q a x = ENNReal.ofReal (W x/W a) ∧
      downExitValue L q a x = ENNReal.ofReal (Z q W x-Z q W a*W x/W a))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V),
    (IsGreatest {a : ℝ | 0 ≤ a ∧ L.ψ a = q} (phi L q) ∧
    IsGreatest {a : ℝ | 0 ≤ a ∧ L.ψ a = q+r} (phi L (q+r)) ∧
    0 < phi L q ∧ phi L q < phi L (q+r) ∧
    (L.BoundedVariation → W 0 = 1/L.drift) ∧
    (¬ L.BoundedVariation → W 0 = 0) ∧
    (0 < L.σ → rightSlopeZero W = ((2/L.σ^2 : ℝ) : EReal)) ∧
    (L.σ = 0 → L.ν (Iio (0 : ℝ)) = ⊤ → rightSlopeZero W = ⊤) ∧
    (L.σ = 0 → L.ν (Iio (0 : ℝ)) < ⊤ →
      rightSlopeZero W = (((q+(L.ν (Iio (0 : ℝ))).toReal)/L.drift^2 : ℝ) : EReal)) ∧
    MonotoneOn (fun x => Real.exp (-phi L q*x)*W x) (Ici 0) ∧
    Tendsto (fun x => Real.exp (-phi L q*x)*W x) atTop
      (𝓝 (1/deriv L.ψ (phi L q))))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V),
    ((∀ x : ℝ, V x-W x = r*convolution W V 0 x) ∧
    (∀ x : ℝ, Ztilt L q r W x =
      r*(∫ y in Ioi (0 : ℝ), Real.exp (-phi L (q+r)*y)*W (x+y))) ∧
    (∀ x : ℝ, 0 < Ztilt L q r W x) ∧
    (∀ x > 0, HasDerivAt (Ztilt L q r W) (g L q r W x) x) ∧
    (∀ b ≥ 0, 0 < g L q r W b))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T),
    (∀ b ≥ 0, ∀ x ≥ 0,
      actualBarrier L q x b T = ENNReal.ofReal (profile L q r W V b x) ∧
      0 ≤ profile L q r W V b x ∧
      (x ≤ b → profile L q r W V b x = r*W x/(phi L (q+r)*g L q r W b)) ∧
      (b = 0 → profile L q r W V b x =
        r*(V x-r*W 0*Wbar V x)/(phi L (q+r)*(phi L (q+r)-r*W 0)) -
          r*Wdouble V x))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L),
    ((∃ μ : Measure ℝ, ScaleMixture L q W μ) ∧
    (∃ μ : Measure ℝ, ScaleMixture L (q+r) V μ) ∧
    ContDiffOn ℝ ⊤ W (Ioi 0) ∧ ContDiffOn ℝ ⊤ V (Ioi 0) ∧
    derivZeroPlus W = rightSlopeZero W ∧
    (∀ x > 0, 0 < iteratedDeriv 3 W x) ∧
    cstar W < ⊤ ∧
    (∀ x, 0 < x → x < classicalBarrier W → iteratedDeriv 2 W x < 0) ∧
    (∀ x > classicalBarrier W, 0 < iteratedDeriv 2 W x))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L),
    (∀ x ≥ 0, valueFunction L q x =
      ENNReal.ofReal (barrierValue W (classicalBarrier W) x))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L),
    (∀ b > 0, ∀ x > 0, x ≠ b →
      deriv (profile L q r W V b) x =
        r*(deriv W x+r*convolution (deriv W) V b x)/(phi L (q+r)*g L q r W b) -
          r*Wbar V (x-b) ∧
      iteratedDeriv 2 (profile L q r W V b) x =
        r*(iteratedDeriv 2 W x+r*V (x-b)*deriv W b+
          r*convolution (iteratedDeriv 2 W) V b x)/(phi L (q+r)*g L q r W b) -
          r*V (x-b) ∧
      iteratedDeriv 3 (profile L q r W V b) x =
        r*(iteratedDeriv 3 W x+r*deriv V (x-b)*deriv W b+
          r*V (x-b)*iteratedDeriv 2 W b+
          r*convolution (iteratedDeriv 3 W) V b x)/(phi L (q+r)*g L q r W b) -
          r*deriv V (x-b))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L),
    (∀ b > 0, smoothFit L q r W b →
      (L.BoundedVariation → ContDiffOn ℝ 2 (profile L q r W V b) (Ioi 0)) ∧
      (¬ L.BoundedVariation → ContDiffOn ℝ 3 (profile L q r W V b) (Ioi 0)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L),
    ((∀ b > 0, HasDerivAt (h L q r W)
      (r*Real.exp (-phi L (q+r)*b)*iteratedDeriv 2 W b) b ∧
      h L q r W b = -r*(∫ y in Ioi b, Real.exp (-phi L (q+r)*y)*iteratedDeriv 2 W y)) ∧
    Tendsto (h L q r W) atTop (𝓝 0))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L),
    (let b := candidate L q r W
    0 ≤ b ∧ b ≤ classicalBarrier W ∧
    (hPositiveAtZero L q r W →
      0 < b ∧ b < classicalBarrier W ∧ smoothFit L q r W b ∧
      ∀ y > 0, (0 ≤ h L q r W y ↔ y ≤ b)) ∧
    (¬ hPositiveAtZero L q r W →
      b = 0 ∧ ∀ y > 0, h L q r W y ≤ 0))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L),
    (candidate L q r W = 0 ↔
      (0 < L.σ ∧ r ≤ L.σ^2/2*phi L (q+r)^2) ∨
      (L.σ = 0 ∧ L.ν (Iio (0 : ℝ)) < ⊤ ∧
        phi L (q+r)^2 ≥ r*((q+(L.ν (Iio (0 : ℝ))).toReal)/L.drift^2+
          phi L (q+r)/L.drift)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (f : ℝ → ℝ) (a : ℝ → ℕ → Ω → ℝ)
    (hzero : ∀ x < 0, f x = 0)
    (hnonneg : ∀ x, 0 ≤ f x) (hcont : ContinuousOn f (Ici 0))
    (hsmooth : KLP2012.SufficientlySmooth L f)
    (hatt : ∀ x ≥ 0, IsPolicy L x T (a x) ∧
      policyValue L q x T (a x) = ENNReal.ofReal (f x))
    (hgen : ∀ x > 0, L.GeneratorIntegrable f x ∧
      discountedGenerator L q f x+r*intervention f x ≤ 0),
    (∀ x ≥ 0, policyValue L q x T (a x) = optimalValue L q x T)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L),
    (∀ y > 0,
      discountedGenerator L q V y = r*V y ∧
      discountedGenerator L q (Wbar V) y = 1+r*Wbar V y ∧
      discountedGenerator L q (Wdouble V) y = y+r*Wdouble V y)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L),
    (let b := candidate L q r W
    let f := profile L q r W V b
    ∀ x > 0, discountedGenerator L q f x =
      if x ≤ b then 0 else -r*(x-b+f b-f x))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L)
    (μ : Measure ℝ) (hμ : ScaleMixture L (q+r) V μ),
    (IntegrableOn (fun t : ℝ => 1/t) (Ioi 0) μ ∧
    (∫ t in Ioi (0 : ℝ), 1/t ∂μ) < 1/(q+r) ∧
    ∀ b ≥ 0, ∀ x > 0, b ≤ x →
      deriv (profile L q r W V b) x =
        mixtureK L q r μ + r*(∫ t in Ioi (0 : ℝ),
          Real.exp (-t*x)*mixtureG L q r W t b ∂μ)/(phi L (q+r)*g L q r W b))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L),
    (let b := candidate L q r W
    let f := profile L q r W V b
    (∀ x, 0 < x → x < b → 1 ≤ deriv f x) ∧
    (∀ x > b, 0 ≤ deriv f x ∧ deriv f x ≤ 1))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L),
    (let b := candidate L q r W
    let f := profile L q r W V b
    ∀ x ≥ 0, intervention f x =
      if x ≤ b then 0 else x-b+f b-f x)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L)
    (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T),
    (let b := candidate L q r W
    0 ≤ b ∧ ∀ x ≥ 0,
      IsPolicy L x T (barrierPayments L x b T) ∧
      actualBarrier L q x b T = optimalValue L q x T ∧
      optimalValue L q x T = ENNReal.ofReal (profile L q r W V b x))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hcm : KLP2012.CompletelyMonotoneDensity L),
    (MonotoneOn (fun r => candidate L q r W) (Ioi 0) ∧
    Tendsto (fun r => candidate L q r W) atTop (𝓝 (classicalBarrier W)) ∧
    (derivZeroPlus W < ⊤ → ∀ᶠ r in 𝓝[>] (0 : ℝ), candidate L q r W = 0) ∧
    (derivZeroPlus W = ⊤ → Tendsto (fun r => candidate L q r W)
      (𝓝[>] (0 : ℝ)) (𝓝 0)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hcm : KLP2012.CompletelyMonotoneDensity L)
    (V : ℝ → ℝ → ℝ) (hV : ∀ r > 0, IsScaleFunction L (q+r) (V r)),
    (∀ x ≥ 0, Tendsto
      (fun r => profile L q r W (V r) (candidate L q r W) x)
      atTop (𝓝 (barrierValue W (classicalBarrier W) x)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T),
    (Measurable (Function.uncurry L.X) ∧
    (∀ n : ℕ, ∀ t : ℝ≥0, MeasurableSet[𝓕 t] {ω | T n ω ≤ t}) ∧
    (∀ n : ℕ, Measurable (fun ω => L.X (T n ω) ω)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (x : ℝ) (a : ℕ → Ω → ℝ) (ha : IsPolicy L x T a),
    (Adapted 𝓕 (paid T a) ∧
    Measurable (Function.uncurry (paid T a)) ∧
    Measurable (Function.uncurry (reserve L x T a)) ∧
    Measurable (ruin L x T a) ∧
    (∀ᵐ ω ∂P, Monotone (fun t => paid T a t ω)) ∧
    (∀ ω t, ContinuousWithinAt (fun s => reserve L x T a s ω) (Ici t) t) ∧
    (∀ᵐ ω ∂P, ∀ n, Tendsto (fun s => reserve L x T a s ω)
      (𝓝[<] (T n ω)) (𝓝 (available L x T a n ω))))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L),
    (Tendsto L.ψ atTop atTop ∧
    0 < deriv L.ψ (phi L q) ∧
    0 < deriv L.ψ (phi L (q+r)) ∧
    (L.BoundedVariation → 0 < L.drift) ∧
    0 ≤ derivZeroPlus W ∧
    (∀ b ≥ 0, 0 < phi L (q+r)*g L q r W b) ∧
    (∀ b > 0, IntegrableOn
      (fun y => Real.exp (-phi L (q+r)*y)*iteratedDeriv 2 W y) (Ioi b)) ∧
    (∀ b > 0, IntegrableOn
      (fun y => Real.exp (-phi L (q+r)*y)*iteratedDeriv 3 W y) (Ioi b)) ∧
    BddAbove (insert 0 {b : ℝ | 0 < b ∧ 0 ≤ h L q r W b}))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L),
    ((∀ b ≥ 0, ContinuousOn (profile L q r W V b) (Ici 0) ∧
      ContDiffOn ℝ 1 (profile L q r W V b) (Ioi 0)) ∧
    let b := candidate L q r W
    let f := profile L q r W V b
    KLP2012.SufficientlySmooth L f ∧
    (∀ x < 0, f x = 0) ∧
    (∀ x, 0 ≤ f x) ∧
    (∀ x > 0, L.GeneratorIntegrable f x))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (hr : 0 < r)
    (W V : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hV : IsScaleFunction L (q+r) V)
    (hcm : KLP2012.CompletelyMonotoneDensity L),
    (cstar W < ⊤ ∧
    (0 < L.σ ∨ L.BoundedVariation ∨ ContDiffOn ℝ 2 (vcstar W) (Ioi 0)) ∧
    (∀ x > classicalBarrier W, L.GeneratorIntegrable (vcstar W) x ∧
      discountedGenerator L q (vcstar W) x ≤ 0) ∧
    (Integrable (L.X 1) P → L.Standing))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (q : ℝ) (hq : 0 < q),
    (∀ x ≥ 0, optimalValue L q x T ≤ valueFunction L q x)) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (f : ℝ → ℝ) (a : ℝ → ℕ → Ω → ℝ)
    (hzero : ∀ x < 0, f x = 0)
    (hnonneg : ∀ x, 0 ≤ f x) (hcont : ContinuousOn f (Ici 0))
    (hsmooth : KLP2012.SufficientlySmooth L f)
    (hatt : ∀ x ≥ 0, IsPolicy L x T (a x) ∧
      policyValue L q x T (a x) = ENNReal.ofReal (f x))
    (hgen : ∀ x > 0, L.GeneratorIntegrable f x ∧
      discountedGenerator L q f x+r*intervention f x ≤ 0),
    (∀ x ≥ 0, ∀ a' : ℕ → Ω → ℝ, IsPolicy L x T a' →
      ∀ t : ℝ≥0,
        (∫⁻ ω, (∑' n, if T n ω ≤ t ∧
          (T n ω : ℝ≥0∞) ≤ ruin L x T a' ω then
          ENNReal.ofReal (Real.exp (-q*(T n ω : ℝ))*a' n ω) else 0) +
          (if (t : ℝ≥0∞) < ruin L x T a' ω then
            ENNReal.ofReal (Real.exp (-q*(t : ℝ))*f (reserve L x T a' t ω))
           else 0) ∂P) ≤ ENNReal.ofReal (f x))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hcm : KLP2012.CompletelyMonotoneDensity L)
    (V : ℝ → ℝ → ℝ) (hV : ∀ r > 0, IsScaleFunction L (q+r) (V r)),
    (let A : ℝ → ℝ → ℝ → ℝ := (fun r b x => W x+r*convolution W (V r) b x-r*W b*Wbar (V r) (x-b)-V r (x-b)*g L q r W b/phi L (q+r))
    let B : ℝ → ℝ → ℝ := (fun r y => r*(V r y/(phi L (q+r))^2-Wdouble (V r) y))
    (∀ r > 0, ∀ b ≥ 0, ∀ x ≥ b,
      profile L q r W (V r) b x =
        r*A r b x/(phi L (q+r)*g L q r W b)+B r (x-b)) ∧
    (∀ b0 x : ℝ, 0 < b0 → b0 < classicalBarrier W → classicalBarrier W < x →
      ∀ ε > 0, ∀ᶠ r in atTop, ∀ b ∈ Icc b0 (classicalBarrier W),
        |A r b x/W b-1| < ε ∧ |B r (x-b)-(x-b)| < ε) ∧
    (∀ y ≥ 0, Tendsto (fun r => B r y) atTop (𝓝 y)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hcm : KLP2012.CompletelyMonotoneDensity L)
    (V : ℝ → ℝ → ℝ) (hV : ∀ r > 0, IsScaleFunction L (q+r) (V r)),
    (classicalBarrier W = 0 →
    let A : ℝ → ℝ → ℝ → ℝ := (fun r b x => W x+r*convolution W (V r) b x-r*W b*Wbar (V r) (x-b)-V r (x-b)*g L q r W b/phi L (q+r))
    (∀ r > 0, candidate L q r W = 0) ∧
    (¬ L.BoundedVariation → ∀ r > 0, ∀ x ≥ 0, A r 0 x = 0) ∧
    (L.BoundedVariation →
      L.ν (Iio (0 : ℝ)) < ⊤ ∧
      Tendsto (fun r => r/(phi L (q+r)*(phi L (q+r)-r*W 0)))
        atTop (𝓝 (divE 1 (derivZeroPlus W))) ∧
      ∀ x ≥ 0, Tendsto (fun r => A r 0 x/W 0) atTop (𝓝 1)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hcm : KLP2012.CompletelyMonotoneDensity L)
    (hσ : 0 < L.σ),
    (let J := ∫⁻ z in Ioo (-1 : ℝ) 0, ENNReal.ofReal |z| ∂L.ν
    let R := fun r : ℝ => L.σ / Real.sqrt (2*r) *
      (r - L.σ^2/2 * phi L (q+r)^2)
    Tendsto (fun r : ℝ => L.σ * phi L (q+r) / Real.sqrt (2*r))
      atTop (𝓝 1) ∧
    (J < ⊤ → Tendsto R atTop (𝓝 L.drift)) ∧
    (J = ⊤ → Tendsto R atTop atTop) ∧
    ((J = ⊤ ∨ (J < ⊤ ∧ 0 < L.drift)) →
      ∀ᶠ r in atTop, 0 < candidate L q r W))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hc : 0 < L.c) (hσ : L.σ = 0) (hν : L.ν = 0)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hF : 𝓕.IsRightContinuous)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A),
    ((∀ᵐ ω ∂P, ∀ t : ℝ≥0, L.X t ω = L.c * (t : ℝ)) ∧
    (∀ x : ℝ, W x = if x < 0 then 0 else Real.exp (q*x/L.c)/L.c) ∧
    cstar W = 0 ∧
    (∀ x ≥ 0, valueFunction L q x = ENNReal.ofReal (x + L.c/q)))) ∧
  (∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (hc : 0 < L.c) (hσ : L.σ = 0) (hν : L.ν = 0)
    (q : ℝ) (hq : 0 < q) (W : ℝ → ℝ) (hW : IsScaleFunction L q W)
    (hF : 𝓕.IsRightContinuous)
    (hcomplete : ∀ A : Set Ω, P A = 0 → MeasurableSet[𝓕 0] A)
    (r : ℝ) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (V : ℝ → ℝ) (hV : IsScaleFunction L (q+r) V),
    (candidate L q r W = 0 ∧
    ∀ x ≥ 0,
      IsPolicy L x T (barrierPayments L x 0 T) ∧
      actualBarrier L q x 0 T = optimalValue L q x T ∧
      optimalValue L q x T = ENNReal.ofReal (r/(q+r)*(x+L.c/q)) ∧
      profile L q r W V 0 x = r/(q+r)*(x+L.c/q))) := by
  exact ⟨@Noba2018.Periodic.clock_properties,
    @Noba2018.Periodic.barrier_construction,
    @Noba2018.Periodic.two_sided_exit,
    @Noba2018.Periodic.scale_preliminaries,
    @Noba2018.Periodic.resolvent,
    @Noba2018.Periodic.lemma3_1,
    @Noba2018.Periodic.remark3_2,
    @Noba2018.Periodic.classical_value,
    @Noba2018.Periodic.lemma4_1,
    @Noba2018.Periodic.lemma4_2,
    @Noba2018.Periodic.h_identity,
    @Noba2018.Periodic.proposition4_1,
    @Noba2018.Periodic.remark4_2,
    @Noba2018.Periodic.lemma5_1,
    @Noba2018.Periodic.lemma5_2,
    @Noba2018.Periodic.lemma5_3,
    @Noba2018.Periodic.lemma5_4,
    @Noba2018.Periodic.proposition5_1,
    @Noba2018.Periodic.lemma5_5,
    @Noba2018.Periodic.optimality,
    @Noba2018.Periodic.lemma6_1,
    @Noba2018.Periodic.proposition6_1,
    @Noba2018.Periodic.observation_measurability,
    @Noba2018.Periodic.policy_measurability,
    @Noba2018.Periodic.analytic_domain,
    @Noba2018.Periodic.profile_regular_domain,
    @Noba2018.Periodic.classical_candidate_generator,
    @Noba2018.Periodic.periodic_classical_domination,
    @Noba2018.Periodic.verification_finite_horizon,
    @Noba2018.Periodic.resolvent_uniform_limit,
    @Noba2018.Periodic.zero_classical_barrier_limit,
    @Noba2018.Periodic.remark4_3,
    @Noba2018.Periodic.positive_drift_classical,
    @Noba2018.Periodic.positive_drift_periodic⟩
