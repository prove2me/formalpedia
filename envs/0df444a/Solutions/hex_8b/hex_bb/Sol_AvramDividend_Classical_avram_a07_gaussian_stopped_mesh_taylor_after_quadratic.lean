-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_gaussian_stopped_mesh_taylor_after_quadratic
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:37:06.871168+00:00
-- url     : https://prove2.me/submissions/62c74071-a286-4a53-85ec-a28fa38a9990

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Order.LeftRightLim
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_de.hex_b2.Thm_AvramDividend_Classical_avram_a07_finite_measure_strict_grid_quadrature_convergence
import Theorems.hex_21.hex_59.Thm_AvramDividend_Classical_avram_p3_g2_original_prepayment_riskProcess_joint_measurable
import Theorems.hex_bc.hex_08.Thm_AvramDividend_Classical_avram_gbB269_original_postpayment_reserve_joint_time_sample_measurable
import Theorems.hex_d1.hex_2a.Thm_AvramDividend_Classical_avram_wave6_06_original_rightcont_stopping_nnreal_real_measurable
import Theorems.hex_e0.hex_89.Thm_AvramDividend_Classical_avram_gbB30_zero_nu_original_generator_exact
import Theorems.hex_b4.hex_62.Thm_AvramDividend_Classical_avram_ubv_top11_original_zero_nu_global_continuous_ae
import Theorems.hex_11.hex_b4.Thm_AvramDividend_Classical_dividendStrategy_rightLimit_has_leftLimits
import Theorems.hex_b1.hex_c6.Thm_AvramDividend_Classical_avram_bv_source14_original_dividend_rightLimit_leftLim_eq_pre
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.MetricSpace.Pseudo.Defs
import Theorems.hex_86.hex_ee.Thm_AvramDividend_Classical_avram_gledger75_original_stopped_levy_and_rightDividend_joint_measurable
import Theorems.hex_f7.hex_ee.Thm_AvramDividend_Classical_avram_wave3_03_dividendStrategy_rightLimit_monotone
import Theorems.hex_70.hex_cb.Thm_AvramDividend_Classical_avram_ubv_top12_original_zero_nu_capped_path_uniform_continuity
import Theorems.hex_07.hex_08.Thm_AvramDividend_Classical_avram_gauss_endpoint_sigma_pos_of_zero_nu_unbounded
import Theorems.hex_d1.hex_d4.Thm_AvramDividend_Classical_avram_wave3_04_postPaymentReserve_stronglyAdapted_rightCont
import Theorems.hex_38.hex_92.Thm_AvramDividend_Classical_avram_a07_gaussian_real_horizon_predictable_quadratic_L2_rate
import Theorems.hex_a1.hex_b5.Thm_AvramDividend_Classical_avram_a07_pathwise_clipped_gaussian_taylor_of_bounded_energy
import Theorems.hex_f5.hex_52.Thm_AvramDividend_Classical_avram_a07_gaussian_positive_stieltjes_left_grid_uniform_L2

open MeasureTheory Set
open scoped NNReal ENNReal
open AvramDividend.Classical
open Filter
open scoped Topology
open ProbabilityTheory

/-- A vanishing second moment yields convergence in probability by Markov's inequality. -/
private theorem a07_square_to_probability {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsFiniteMeasure P] (U : ℕ → Ω → ℝ)
    (hInt : ∀ j, Integrable (fun ω => (U j ω)^2) P)
    (hMom : Tendsto (fun j => ∫ ω, (U j ω)^2 ∂P) atTop (𝓝 0)) :
    TendstoInMeasure P U atTop (fun _ => 0) := by
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro ε hε
  have hε2 : 0 < ε^2 := by positivity
  have hh : Tendsto (fun j => (∫ ω, (U j ω)^2 ∂P) / ε^2) atTop (𝓝 0) := by
    simpa using hMom.div_const (ε^2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun j => by positivity) (fun j => ?_)
  apply (le_div_iff₀ hε2).mpr
  have hs := mul_meas_ge_le_integral_of_nonneg
    (μ := P) (f := fun ω => (U j ω)^2)
    (Eventually.of_forall fun ω => sq_nonneg _) (hInt j) (ε^2)
  have hset : {ω | ε ≤ dist (U j ω) 0} ⊆ {ω | ε^2 ≤ (U j ω)^2} := by
    intro ω hω
    change ε ≤ dist (U j ω) 0 at hω
    rw [Real.dist_eq, sub_zero] at hω
    change ε^2 ≤ (U j ω)^2
    calc
      ε^2 ≤ |U j ω|^2 := pow_le_pow_left₀ hε.le hω 2
      _ = _ := sq_abs _
  calc
    _ ≤ P.real {ω | ε^2 ≤ (U j ω)^2} * ε^2 :=
      mul_le_mul_of_nonneg_right (measureReal_mono hset) hε2.le
    _ ≤ _ := by simpa [mul_comm] using hs

/-- Transfer convergence in probability from measurable patches agreeing on
events that occur eventually almost surely. -/
private theorem a07_transfer_measure {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P]
    (A B : ℕ → Ω → ℝ) (f : Ω → ℝ) (good : ℕ → Set Ω)
    (hG : ∀ j, MeasurableSet (good j))
    (hEq : ∀ j ω, ω ∈ good j → A j ω = B j ω)
    (hEventually : ∀ᵐ ω ∂P, ∀ᶠ j in atTop, ω ∈ good j)
    (hPatch : TendstoInMeasure P B atTop f) :
    TendstoInMeasure P A atTop f := by
  classical
  let I : ℕ → Ω → ℝ := fun j ω => if ω ∈ good j then 0 else 1
  have hI : TendstoInMeasure P I atTop (fun _ => 0) := by
    apply tendstoInMeasure_of_tendsto_ae
      (fun j => (Measurable.ite (hG j) measurable_const measurable_const :
        Measurable (I j)).aestronglyMeasurable)
    filter_upwards [hEventually] with ω hω
    exact tendsto_const_nhds.congr' (hω.mono (fun j hj => by simp [I, hj]))
  have hBad : Tendsto (fun j => P (good j)ᶜ) atTop (𝓝 0) := by
    have hh := tendstoInMeasure_iff_dist.mp hI 1 (by norm_num)
    have hset (j : ℕ) : {ω | (1 : ℝ) ≤ dist (I j ω) 0} = (good j)ᶜ := by
      ext ω
      by_cases h : ω ∈ good j <;> simp [I, h, Real.dist_eq]
    simpa only [hset] using hh
  rw [tendstoInMeasure_iff_dist] at hPatch ⊢
  intro ε hε
  have hh := (hPatch ε hε).add hBad
  rw [add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hh
    (fun _ => by positivity) (fun j => ?_)
  calc
    _ ≤ P ({ω | ε ≤ dist (B j ω) (f ω)} ∪ (good j)ᶜ) := by
      apply measure_mono
      intro ω hω
      by_cases h : ω ∈ good j
      · left
        change ε ≤ dist (B j ω) (f ω)
        rw [← hEq j ω h]
        exact hω
      · exact Or.inr h
    _ ≤ _ := measure_union_le _ _


theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ}
    (X : SpectrallyNegativeLevy P 𝓕) (hX : X.Standing)
    (hBV : ¬ X.BoundedVariation) (hν : X.ν = 0)
    (q : ℝ) (v : ℝ → ℝ) (a b l u : ℝ) (hal : a < l) (hub : u < b)
    (hv : ContDiffOn ℝ 2 v (Ioo a b))
    (x : ℝ) (D : ℝ≥0 → Ω → ℝ) (hD : IsDividendStrategy 𝓕 D)
    (ρ : Ω → ℝ≥0) (T : ℝ≥0)
    (hStop : IsStoppingTime 𝓕.rightCont (fun ω => (ρ ω : WithTop ℝ≥0)))
    (hBound : ∀ ω, ρ ω ≤ T)
    (hInitial : ∀ ω, x - rightLimit D 0 ω ∈ Icc l u)
    (hActive : ∀ ω t, 0 < t → t < ρ ω →
      riskProcess X x D t ω ∈ Icc l u ∧
      (riskProcess X x D t ω - (rightLimit D t ω - D t ω)) ∈ Icc l u)
    (hTerminal : ∀ᵐ ω ∂P, 0 < ρ ω → riskProcess X x D (ρ ω) ω ∈ Icc l u) :
  let pre : ℝ≥0 → Ω → ℝ := riskProcess X x D
  let jump : ℝ≥0 → Ω → ℝ := fun t ω => rightLimit D t ω - D t ω
  let post : ℝ≥0 → Ω → ℝ := fun t ω => pre t ω - jump t ω
  let toll : Ω → ℝ → ℝ := fun ω s =>
    if jump s.toNNReal ω = 0 then deriv v (pre s.toNNReal ω)
    else (v (pre s.toNNReal ω) - v (post s.toNNReal ω)) / jump s.toNNReal ω
  let paid : Ω → ℝ → ℝ := fun ω s => Real.exp (-(q * s)) * toll ω s
  let finish : Ω → ℝ := fun ω =>
    if ρ ω = 0 then post (ρ ω) ω else pre (ρ ω) ω
  let driftTerm : Ω → ℝ → ℝ := fun ω s =>
    Real.exp (-(q * s)) * (X.generator v (pre s.toNNReal ω) - q * v (pre s.toNNReal ω))
  let clamp : ℝ → ℝ := fun y => max l (min u y)
  let R : ℝ≥0 → Ω → ℝ := fun t ω => X.X t ω - (t : ℝ) * X.c
  let step : ℕ → ℝ≥0 := fun j => T / ((j + 1 : ℕ) : ℝ≥0)
  let left : ℕ → ℕ → ℝ≥0 := fun j i => (i : ℝ≥0) * step j
  let weight : ℕ → ℕ → Ω → ℝ := fun j i ω =>
    if ρ ω ≤ left j i then 0 else
      Real.exp (-(q * (left j i : ℝ))) * deriv v (clamp (post (left j i) ω))
  let S : ℕ → Ω → ℝ := fun j ω => ∑ i ∈ Finset.range (j + 1),
    weight j i ω * (R (left j i + step j) ω - R (left j i) ω)
  let residual : Ω → ℝ := fun ω =>
    (Real.exp (-(q * (ρ ω : ℝ))) * v (finish ω) +
      (∫ s in Ioo (0 : ℝ) (ρ ω : ℝ), paid ω s ∂(dividendMeasure D ω))) -
        v (post 0 ω) - (∫ s in Ico (0 : ℝ) (ρ ω : ℝ), driftTerm ω s)
  let g : ℕ → ℕ → Ω → ℝ≥0 := fun j i ω => min (left j i) (ρ ω)
  let Y : ℝ≥0 → Ω → ℝ := fun t ω => if t = ρ ω then finish ω else post t ω
  let E : ℝ≥0 → ℝ := fun t => Real.exp (-(q * (t : ℝ)))
  let Z : ℕ → ℕ → Ω → ℝ := fun j i ω =>
    Y (g j i ω) ω + X.X (g j (i+1) ω) ω - X.X (g j i ω) ω
  let Pay : ℕ → Ω → ℝ := fun j ω => ∑ i ∈ Finset.range (j+1),
    E (g j (i+1) ω) * (v (Z j i ω) - v (Y (g j (i+1) ω) ω))
  let Drift : ℕ → Ω → ℝ := fun j ω => ∑ i ∈ Finset.range (j+1),
    E (g j i ω) * (X.generator v (Y (g j i ω) ω) - q * v (Y (g j i ω) ω)) *
      ((g j (i+1) ω : ℝ) - (g j i ω : ℝ))
  let Driver : ℕ → Ω → ℝ := fun j ω => ∑ i ∈ Finset.range (j+1),
    (E (g j (i+1) ω) * v (Z j i ω) - E (g j i ω) * v (Y (g j i ω) ω))
  let H : ℕ → ℕ → Ω → ℝ := fun j i ω =>
    if ρ ω ≤ left j i then 0 else
      E (left j i) * iteratedDeriv 2 v (clamp (post (left j i) ω)) / 2
  let Q : ℕ → Ω → ℝ := fun j ω => ∑ i ∈ Finset.range (j+1),
    H j i ω * ((R (left j (i+1)) ω - R (left j i) ω)^2 -
      (step j : ℝ) * X.σ^2)
  TendstoInMeasure P (fun j ω => Driver j ω - S j ω - Drift j ω - Q j ω) atTop (fun _ => 0) := by 
  classical
  intro pre jump post toll paid finish driftTerm clamp R step left weight S residual
  intro g Y E Z Pay Drift Driver H Q
  letI : IsProbabilityMeasure P := X.isProbability
  obtain ⟨ω₀, hω₀⟩ := nonempty_of_measure_ne_zero
    (μ := P) (s := Set.univ) (by simp)
  have hlu : l ≤ u := (hInitial ω₀).1.trans (hInitial ω₀).2
  have hband : Icc l u ⊆ Ioo a b :=
    fun y hy => ⟨hal.trans_le hy.1, hy.2.trans_lt hub⟩
  have hclamp (y : ℝ) : clamp y ∈ Icc l u :=
    ⟨le_max_left _ _, max_le hlu (min_le_left _ _)⟩
  have hclamp_eq (y : ℝ) (hy : y ∈ Icc l u) : clamp y = y := by
    simp [clamp, min_eq_right hy.2, max_eq_right hy.1]
  have hc₁ := hv.continuousOn_deriv_of_isOpen isOpen_Ioo (by norm_num)
  have hc₂ : ContinuousOn (iteratedDeriv 2 v) (Ioo a b) := by
    have hWithin : ContinuousOn (iteratedDerivWithin 2 v (Ioo a b)) (Ioo a b) :=
      hv.continuousOn_iteratedDerivWithin (by norm_num) isOpen_Ioo.uniqueDiffOn
    apply hWithin.congr
    intro y hy
    exact (iteratedDerivWithin_of_isOpen isOpen_Ioo hy).symm
  let A : ℝ → ℝ := fun y =>
    X.σ^2/2 * iteratedDeriv 2 v y + X.c * deriv v y - q * v y
  have hA : ContinuousOn A (Ioo a b) :=
    ((continuousOn_const.mul hc₂).add (continuousOn_const.mul hc₁)).sub
      (continuousOn_const.mul hv.continuousOn)
  let F : ℝ → ℝ := fun y => A (clamp y)
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (hA.continuousAt (isOpen_Ioo.mem_nhds (hband (hclamp y)))).comp
      ((continuous_const.max (continuous_const.min continuous_id)).continuousAt)
  have hFeq (y : ℝ) (hy : y ∈ Icc l u) :
      F y = X.generator v y - q*v y := by
    rw [(avram_gbB30_zero_nu_original_generator_exact X hν v y).2]
    simp [F, A, hclamp_eq y hy]
  have hgMono (j : ℕ) (ω : Ω) : Monotone (fun i => g j i ω) := by
    intro i k hik
    exact min_le_min_right _ (mul_le_mul_of_nonneg_right
      (by exact_mod_cast hik) ((by positivity)))
  have hg0 (j : ℕ) (ω : Ω) : g j 0 ω = 0 := by simp [g, left]
  have hg1 (j : ℕ) (ω : Ω) : g j (j+1) ω = ρ ω := by
    have hn : (((j+1 : ℕ) : ℝ≥0)) ≠ 0 := by positivity
    have hleft : left j (j+1) = T := by
      dsimp [left, step]
      rw [mul_comm, div_mul_cancel₀ _ hn]
    simp [g, hleft, min_eq_right (hBound ω)]
  have hnext (j i : ℕ) : left j (i+1) = left j i + step j := by
    dsimp [left]
    push_cast
    ring
  have hgLe (j i : ℕ) (ω : Ω) : g j i ω ≤ ρ ω := min_le_right _ _
  have hwidth (j i : ℕ) (ω : Ω) :
      (g j (i+1) ω : ℝ) - (g j i ω : ℝ) ≤ (step j : ℝ) := by
    by_cases hh : left j i ≤ ρ ω
    · have hnextle : g j (i+1) ω ≤ left j i + step j := by
        rw [← hnext]
        exact min_le_left _ _
      have hreal : (g j (i+1) ω : ℝ) ≤ (left j i : ℝ) + (step j : ℝ) := by
        exact_mod_cast hnextle
      rw [show g j i ω = left j i from min_eq_left hh]
      linarith
    · have hcur : g j i ω = ρ ω := min_eq_right (le_of_not_ge hh)
      have hreal : (g j (i+1) ω : ℝ) ≤ (ρ ω : ℝ) :=
        NNReal.coe_le_coe.mpr (hgLe j (i+1) ω)
      rw [hcur]
      linarith [NNReal.coe_nonneg (step j)]
  have hstep0 : Tendsto (fun j => (step j : ℝ)) atTop (𝓝 0) := by
    simpa [step, NNReal.coe_div, NNReal.coe_natCast, Function.comp_def, Nat.cast_add] using
      ((tendsto_const_div_atTop_nhds_zero_nat (T : ℝ)).comp
        (tendsto_add_atTop_nat 1))
  have hpost0 (ω : Ω) : post 0 ω ∈ Icc l u := by
    simpa [post, pre, jump, riskProcess, X.X_zero, hD.1] using hInitial ω
  have hpostActive (ω : Ω) (t : ℝ≥0) (ht : t < ρ ω) :
      post t ω ∈ Icc l u := by
    by_cases h : t = 0
    · simpa [h] using hpost0 ω
    · exact (hActive ω t (bot_lt_iff_ne_bot.mpr h) ht).2
  let coeff : ℕ → ℕ → Ω → ℝ := fun j i ω => E (g j i ω) * F (Y (g j i ω) ω)
  let Drift₀ : ℕ → Ω → ℝ := fun j ω => ∑ i ∈ Finset.range (j+1),
    coeff j i ω * ((g j (i+1) ω : ℝ) - (g j i ω : ℝ))
  have hEq (j : ℕ) (ω : Ω) : Drift₀ j ω = Drift j ω := by
    apply Finset.sum_congr rfl
    intro i hi
    by_cases h : g j i ω = ρ ω
    · have hh : g j (i+1) ω = ρ ω :=
        le_antisymm (hgLe j (i+1) ω) (h ▸ hgMono j ω (Nat.le_succ i))
      simp [coeff, h, hh]
    · have ht : g j i ω < ρ ω := lt_of_le_of_ne (hgLe j i ω) h
      have hy : Y (g j i ω) ω ∈ Icc l u := by
        simpa [Y, h] using hpostActive ω (g j i ω) ht
      simp only [coeff, hFeq _ hy]
  have hp : Measurable (fun z : ℝ≥0 × Ω => pre z.1 z.2) :=
    avram_p3_g2_original_prepayment_riskProcess_joint_measurable X x D hD
  have hz : Measurable (fun z : ℝ≥0 × Ω => post z.1 z.2) := by
    convert avram_gbB269_original_postpayment_reserve_joint_time_sample_measurable X x D hD using 1
    funext z
    dsimp [post, pre, jump, riskProcess]
    ring
  have hρr := avram_wave6_06_original_rightcont_stopping_nnreal_real_measurable ρ hStop
  have hρ : Measurable ρ := by
    convert hρr.real_toNNReal using 1
    funext ω
    simp
  have hf : Measurable finish := Measurable.ite (hρ (measurableSet_singleton 0))
    (hz.comp (hρ.prodMk measurable_id)) (hp.comp (hρ.prodMk measurable_id))
  have hgm (j i : ℕ) : Measurable (g j i) := measurable_const.min hρ
  have hYm (j i : ℕ) : Measurable (fun ω => Y (g j i ω) ω) :=
    Measurable.ite (measurableSet_eq_fun (hgm j i) hρ) hf
      (hz.comp ((hgm j i).prodMk measurable_id))
  have hcm (j i : ℕ) : Measurable (coeff j i) :=
    (Real.measurable_exp.comp
      ((measurable_const.mul (measurable_coe_nnreal_real.comp (hgm j i))).neg)).mul
      (hF.measurable.comp (hYm j i))
  have hm (j : ℕ) : AEStronglyMeasurable (Drift j) P := by
    have hh : Measurable (Drift₀ j) := by
      apply Finset.measurable_sum
      intro i hi
      exact (hcm j i).mul
        ((measurable_coe_nnreal_real.comp (hgm j (i+1))).sub
          (measurable_coe_nnreal_real.comp (hgm j i)))
    exact hh.aestronglyMeasurable.congr (Eventually.of_forall (hEq j))
  let L := (a+l)/2
  let U := (u+b)/2
  have hL : a < L ∧ L < l := by dsimp [L]; constructor <;> linarith
  have hU : u < U ∧ U < b := by dsimp [U]; constructor <;> linarith
  have hBand : Icc L U ⊆ Ioo a b :=
    fun y hy => ⟨hL.1.trans_le hy.1, hy.2.trans_lt hU.2⟩
  have hInner : Icc l u ⊆ Icc L U :=
    fun y hy => ⟨hL.2.le.trans hy.1, hy.2.trans hU.1.le⟩
  have hYband (ω : Ω) (hterm : 0 < ρ ω → pre (ρ ω) ω ∈ Icc l u)
      (t : ℝ≥0) (ht : t ≤ ρ ω) : Y t ω ∈ Icc l u := by
    by_cases hh : t = ρ ω
    · subst t
      by_cases hzero : ρ ω = 0
      · simpa [Y, finish, hzero] using hpost0 ω
      · simpa [Y, finish, hzero] using hterm (bot_lt_iff_ne_bot.mpr hzero)
    · simpa [Y, hh] using hpostActive ω t (lt_of_le_of_ne ht hh)
  let good : ℕ → Set Ω := fun j => {ω | ∀ i ∈ Finset.range (j+1),
    Z j i ω ∈ Icc L U ∧ Y (g j i ω) ω ∈ Icc L U}
  have hZm (j i : ℕ) : Measurable (Z j i) := by
    have hXm (k : ℕ) : Measurable (fun ω => X.X (g j k ω) ω) :=
      (avram_gledger75_original_stopped_levy_and_rightDividend_joint_measurable
        X hX D hD ρ hStop (step j) k).1
    exact ((hYm j i).add (hXm (i+1))).sub (hXm i)
  have hGoodMeas (j : ℕ) : MeasurableSet (good j) := by
    have heq : good j = ⋂ i : ℕ, {ω | i ∈ Finset.range (j+1) →
        Z j i ω ∈ Icc L U ∧ Y (g j i ω) ω ∈ Icc L U} := by
      ext ω
      simp [good]
    rw [heq]
    apply MeasurableSet.iInter
    intro i
    by_cases hi : i ∈ Finset.range (j+1)
    · simp only [hi, true_implies]
      exact ((hZm j i) measurableSet_Icc).inter ((hYm j i) measurableSet_Icc)
    · simp [hi]
  let V : ℝ → ℝ := (Ioo a b).piecewise v (fun _ => 0)
  have hV : Measurable V :=
    hv.continuousOn.measurable_piecewise continuous_const.continuousOn measurableSet_Ioo
  let Driver₀ : ℕ → Ω → ℝ := fun j ω => ∑ i ∈ Finset.range (j+1),
    (E (g j (i+1) ω) * V (Z j i ω) - E (g j i ω) * V (Y (g j i ω) ω))
  have hPatch (j : ℕ) : Measurable (Driver₀ j) := by
    apply Finset.measurable_sum
    intro i hi
    have he (k : ℕ) : Measurable (fun ω => E (g j k ω)) :=
      Real.measurable_exp.comp
        ((measurable_const.mul (measurable_coe_nnreal_real.comp (hgm j k))).neg)
    exact ((he (i+1)).mul (hV.comp (hZm j i))).sub
      ((he i).mul (hV.comp (hYm j i)))
  have hSame (j : ℕ) (ω : Ω) (h : ω ∈ good j) : Driver j ω = Driver₀ j ω := by
    apply Finset.sum_congr rfl
    intro i hi
    obtain ⟨hZ,hY⟩ := h i hi
    simp [V, Set.piecewise_eq_of_mem _ _ _ (hBand hZ),
      Set.piecewise_eq_of_mem _ _ _ (hBand hY)]
  have hGood : ∀ᵐ ω ∂P, ∀ᶠ j in atTop, ω ∈ good j := by
    filter_upwards [hTerminal,
      avram_ubv_top12_original_zero_nu_capped_path_uniform_continuity X hν T]
      with ω hterm hUC
    let η := min (l-L) (U-u)
    have hη : 0 < η := lt_min (sub_pos.mpr hL.2) (sub_pos.mpr hU.1)
    obtain ⟨d, hd, hX⟩ := Metric.uniformContinuousOn_iff.mp hUC η hη
    have hSmall := (Metric.tendsto_atTop.mp hstep0) d hd
    obtain ⟨N,hN⟩ := hSmall
    refine eventually_atTop.mpr ⟨N, ?_⟩
    intro j hj
    intro i hi
    have hs : g j i ω ∈ Icc 0 T :=
      ⟨by positivity, (hgLe j i ω).trans (hBound ω)⟩
    have ht : g j (i+1) ω ∈ Icc 0 T :=
      ⟨by positivity, (hgLe j (i+1) ω).trans (hBound ω)⟩
    have hw := hwidth j i ω
    have hm := NNReal.coe_le_coe.mpr (hgMono j ω (Nat.le_succ i))
    have hd' : dist (g j (i+1) ω) (g j i ω) < d := by
      rw [NNReal.dist_eq, abs_of_nonneg (sub_nonneg.mpr hm)]
      have h := hN j hj
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (NNReal.coe_nonneg _)] at h
      exact hw.trans_lt h
    have hInc := hX _ ht _ hs hd'
    rw [Real.dist_eq] at hInc
    have hY := hYband ω hterm _ (hgLe j i ω)
    have hYn := hYband ω hterm _ (hgLe j (i+1) ω)
    refine ⟨?_, hInner hY⟩
    have habs := abs_lt.mp hInc
    have hlη : η ≤ l-L := min_le_left _ _
    have huη : η ≤ U-u := min_le_right _ _
    change L ≤ Z j i ω ∧ Z j i ω ≤ U
    dsimp [Z]
    constructor <;> linarith [hY.1,hY.2,habs.1,habs.2,hlη,huη]
  let e : ℝ → ℝ := fun t => Real.exp (-(q*t))
  have he : ContDiff ℝ 2 e := by dsimp [e]; fun_prop
  have heDeriv (t : ℝ) : deriv e t = -q*e t := by
    have hd := (Real.hasDerivAt_exp (-(q*t))).comp t
      (((hasDerivAt_id t).const_mul q).neg)
    simpa [e, mul_comm, Function.comp_def, Pi.neg_apply] using hd.deriv
  have hXmeas (t : ℝ≥0) : Measurable (X.X t) :=
    (X.adapted t).mono (𝓕.le t) le_rfl
  have hRmeas (t : ℝ≥0) : Measurable (R t) :=
    (hXmeas t).sub measurable_const
  have hHcont : Continuous (fun y : ℝ => iteratedDeriv 2 v (clamp y)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (hc₂.continuousAt (isOpen_Ioo.mem_nhds (hband (hclamp y)))).comp
      ((continuous_const.max (continuous_const.min continuous_id)).continuousAt)
  have hHmeas (j i : ℕ) : Measurable (H j i) := by
    have hpost : Measurable[𝓕.rightCont (left j i)] (post (left j i)) := by
      convert (avram_wave3_04_postPaymentReserve_stronglyAdapted_rightCont
        X x D hD (left j i)).measurable using 1
      funext ω
      dsimp [post,pre,jump,riskProcess]
      ring
    have hmask : MeasurableSet[𝓕.rightCont (left j i)] {ω | ρ ω ≤ left j i} := by
      convert hStop (left j i) using 1
      ext ω
      exact (WithTop.coe_le_coe (α := ℝ≥0)).symm
    have hh : Measurable[𝓕.rightCont (left j i)] (H j i) :=
      Measurable.ite hmask measurable_const
        ((measurable_const.mul (hHcont.measurable.comp hpost)).div_const 2)
    exact hh.mono (𝓕.rightCont.le _) le_rfl
  have hQm (j : ℕ) : AEStronglyMeasurable (Q j) P := by
    apply Measurable.aestronglyMeasurable
    apply Finset.measurable_sum
    intro i hi
    exact (hHmeas j i).mul
      ((((hRmeas (left j (i+1))).sub (hRmeas (left j i))).pow_const 2).sub measurable_const)
  obtain ⟨B₀,hB₀,hL2⟩ := avram_a07_gaussian_positive_stieltjes_left_grid_uniform_L2
    X hX hBV hν q v a b l u hal hub hv x D hD ρ T hStop hBound hInitial hActive hTerminal
  have hSm (j : ℕ) : AEStronglyMeasurable (S j) P := (hL2 j).1.aestronglyMeasurable
  let Err : ℕ → Ω → ℝ := fun j ω => Driver j ω-S j ω-Drift j ω-Q j ω
  let Err₀ : ℕ → Ω → ℝ := fun j ω => Driver₀ j ω-S j ω-Drift j ω-Q j ω
  have hErrMeas (j : ℕ) : AEStronglyMeasurable (Err₀ j) P :=
    (((hPatch j).aestronglyMeasurable.sub (hSm j)).sub (hm j)).sub (hQm j)
  have hErrEq (j : ℕ) (ω : Ω) (hg : ω ∈ good j) : Err j ω=Err₀ j ω := by
    simp [Err,Err₀,hSame j ω hg]
  let J : ℕ → Ω → ℝ := fun m ω =>
    ∑ i ∈ Finset.range (m+1), ((R (left m (i+1)) ω-R (left m i) ω)^2 -
      (step m : ℝ)*X.σ^2)
  have hσ := avram_gauss_endpoint_sigma_pos_of_zero_nu_unbounded X hν hBV
  have hRate := avram_a07_gaussian_real_horizon_predictable_quadratic_L2_rate
    X hν hσ T (fun _ _ _ => 1) 1 (by norm_num)
    (fun _ _ _ => by norm_num) (fun _ _ => measurable_const)
  have hRateJ (m : ℕ) : Integrable (fun ω => (J m ω)^2) P ∧
      (∫ ω, (J m ω)^2 ∂P) ≤ 8*X.σ^4*(T : ℝ)^2 / ((m : ℝ)+1) := by
    have hEq : J m = fun ω => ∑ i ∈ Finset.range (m+1),
        ((X.X (left m (i+1)) ω-X.X (left m i) ω-(step m : ℝ)*X.c)^2 -
          (step m : ℝ)*X.σ^2) := by
      funext ω
      apply Finset.sum_congr rfl
      intro i hi
      dsimp [J,R]
      rw [hnext]
      push_cast
      ring
    rw [hEq]
    simpa [left,step] using hRate m
  have hJprob : TendstoInMeasure P J atTop (fun _ => 0) := by
    apply a07_square_to_probability P J (fun j => (hRateJ j).1)
    have hlim : Tendsto (fun j : ℕ => 8*X.σ^4*(T : ℝ)^2 / ((j : ℝ)+1))
        atTop (𝓝 0) := by
      simpa [Function.comp_def,Nat.cast_add] using
        ((tendsto_const_div_atTop_nhds_zero_nat (8*X.σ^4*(T : ℝ)^2)).comp
          (tendsto_add_atTop_nat 1))
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
      (fun j => integral_nonneg fun ω => sq_nonneg _) (fun j => (hRateJ j).2)
  have hscale (m : ℕ) : ((m+1 : ℕ) : ℝ)*(step m : ℝ)=(T : ℝ) := by
    have hden : (((m+1 : ℕ) : ℝ)) ≠ 0 := by positivity
    simp only [step,NNReal.coe_div,NNReal.coe_natCast]
    rw [mul_comm,div_mul_cancel₀ _ hden]
  have hstepLe (m : ℕ) : (step m : ℝ) ≤ (T : ℝ) := by
    simp only [step,NNReal.coe_div,NNReal.coe_natCast]
    exact div_le_self (NNReal.coe_nonneg T) (by exact_mod_cast (Nat.succ_le_succ (Nat.zero_le m)))
  have hEnergy (m : ℕ) (ω : Ω) :
      (∑ i ∈ Finset.range (m+1), (X.X (left m (i+1)) ω-X.X (left m i) ω)^2) ≤
        2*(J m ω+(T : ℝ)*X.σ^2)+2*(T : ℝ)^2*X.c^2 := by
    have hJ : (∑ i ∈ Finset.range (m+1),
      (R (left m (i+1)) ω-R (left m i) ω)^2) = J m ω+(T : ℝ)*X.σ^2 := by
      dsimp [J]
      rw [Finset.sum_sub_distrib]
      simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      rw [← mul_assoc,hscale]
      ring
    have hCell (i : ℕ) :
        (X.X (left m (i+1)) ω-X.X (left m i) ω)^2 ≤
        2*(R (left m (i+1)) ω-R (left m i) ω)^2+2*((step m : ℝ)*X.c)^2 := by
      have heq : X.X (left m (i+1)) ω-X.X (left m i) ω =
          R (left m (i+1)) ω-R (left m i) ω+(step m : ℝ)*X.c := by
        dsimp [R]
        rw [hnext]
        push_cast
        ring
      rw [heq]
      nlinarith [sq_nonneg (R (left m (i+1)) ω-R (left m i) ω-(step m : ℝ)*X.c)]
    calc
      _ ≤ ∑ i ∈ Finset.range (m+1),
        (2*(R (left m (i+1)) ω-R (left m i) ω)^2+2*((step m : ℝ)*X.c)^2) :=
        Finset.sum_le_sum (fun i _ => hCell i)
      _ = 2*(J m ω+(T : ℝ)*X.σ^2)+
          2*(T : ℝ)*(step m : ℝ)*X.c^2 := by
        rw [Finset.sum_add_distrib,← Finset.mul_sum,hJ]
        simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        have hh : ((m+1 : ℕ) : ℝ)*(2*((step m : ℝ)*X.c)^2) =
            2*(((m+1 : ℕ) : ℝ)*(step m : ℝ))*(step m : ℝ)*X.c^2 := by ring
        rw [hh,hscale]
      _ ≤ _ := by
        apply add_le_add_right
        have hh := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hstepLe m) (show 0 ≤ 2*(T : ℝ) by positivity))
          (sq_nonneg X.c)
        simpa only [pow_two,mul_assoc] using hh
  apply a07_transfer_measure Err Err₀ (fun _ => 0) good hGoodMeas hErrEq hGood
  apply (exists_seq_tendstoInMeasure_atTop_iff hErrMeas).2
  intro ns hns
  obtain ⟨ks,hks,hAE⟩ := (hJprob.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ks,hks,?_⟩
  filter_upwards [hAE,hTerminal,hGood,
    avram_ubv_top11_original_zero_nu_global_continuous_ae X hν] with ω hj hterm hgood hcont
  let n := ns ∘ ks
  have hn : Tendsto n atTop atTop := hns.tendsto_atTop.comp hks.tendsto_atTop
  have hJsmall : ∀ᶠ k in atTop, J (n k) ω < 1 :=
    hj.eventually_lt (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1))
      (by norm_num)
  have hEn : ∃ K : ℝ, ∀ᶠ k in atTop,
      (∑ i ∈ Finset.range (n k+1), (X.X (left (n k) (i+1)) ω-X.X (left (n k) i) ω)^2) ≤ K := by
    refine ⟨2*(1+(T : ℝ)*X.σ^2)+2*(T : ℝ)^2*X.c^2,?_⟩
    filter_upwards [hJsmall] with k hk
    have hh := hEnergy (n k) ω
    linarith
  have hDet := avram_a07_pathwise_clipped_gaussian_taylor_of_bounded_energy
    (fun t => X.X t ω) (fun t => Y t ω) hcont (ρ ω) T (hBound ω)
    v e a b l u X.c X.σ hal hub hlu hv he
    (hYband ω hterm) n hn hEn
  let A₀ : ℕ → ℕ → ℝ := fun j i => if ρ ω ≤ left j i then 0 else
    e (left j i : ℝ)*deriv v (Y (left j i) ω)
  let H₀ : ℕ → ℕ → ℝ := fun j i => if ρ ω ≤ left j i then 0 else
    e (left j i : ℝ)*iteratedDeriv 2 v (Y (left j i) ω)/2
  let S₀ : ℕ → ℝ := fun j => ∑ i ∈ Finset.range (j+1),
    A₀ j i*(R (left j (i+1)) ω-R (left j i) ω)
  let Q₀ : ℕ → ℝ := fun j => ∑ i ∈ Finset.range (j+1),
    H₀ j i*((R (left j (i+1)) ω-R (left j i) ω)^2-(step j : ℝ)*X.σ^2)
  let D₀ : ℕ → ℝ := fun j => ∑ i ∈ Finset.range (j+1),
    (e (g j i ω : ℝ)*(X.c*deriv v (Y (g j i ω) ω)+
      X.σ^2/2*iteratedDeriv 2 v (Y (g j i ω) ω))+
      deriv e (g j i ω : ℝ)*v (Y (g j i ω) ω))*
      ((g j (i+1) ω : ℝ)-(g j i ω : ℝ))
  change Tendsto (fun k => Driver (n k) ω-S₀ (n k)-D₀ (n k)-Q₀ (n k))
    atTop (𝓝 0) at hDet
  have hS₀ (j : ℕ) : S₀ j = S j ω := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hnext]
    by_cases hh : ρ ω ≤ left j i
    · simp [A₀,weight,hh]
    · have hlt := lt_of_not_ge hh
      have hp' := hpostActive ω (left j i) hlt
      simp [A₀,weight,hh,Y,ne_of_lt hlt,hclamp_eq _ hp',e]
  have hQ₀ (j : ℕ) : Q₀ j = Q j ω := by
    apply Finset.sum_congr rfl
    intro i hi
    by_cases hh : ρ ω ≤ left j i
    · simp [H₀,H,hh]
    · have hlt := lt_of_not_ge hh
      have hp' := hpostActive ω (left j i) hlt
      simp [H₀,H,hh,Y,ne_of_lt hlt,hclamp_eq _ hp',e,E]
  have hD₀ (j : ℕ) : D₀ j = Drift j ω := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [heDeriv,(avram_gbB30_zero_nu_original_generator_exact X hν v _).2]
    simp only [e,E]
    ring
  have hActual : Tendsto (fun k => Err (n k) ω) atTop (𝓝 0) := by
    exact hDet.congr (fun k => by rw [hS₀,hQ₀,hD₀])
  have hgood' := hn.eventually hgood
  exact hActual.congr' (hgood'.mono (fun k hk => hErrEq (n k) ω hk))
