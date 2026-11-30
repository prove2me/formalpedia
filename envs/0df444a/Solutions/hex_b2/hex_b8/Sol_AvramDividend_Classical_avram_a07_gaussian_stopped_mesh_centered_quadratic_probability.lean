-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_gaussian_stopped_mesh_centered_quadratic_probability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:21:12.026889+00:00
-- url     : https://prove2.me/submissions/95477930-956e-4f18-8560-f3fae91cced0

import Theorems.hex_07.hex_08.Thm_AvramDividend_Classical_avram_gauss_endpoint_sigma_pos_of_zero_nu_unbounded
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Theorems.hex_d1.hex_d4.Thm_AvramDividend_Classical_avram_wave3_04_postPaymentReserve_stronglyAdapted_rightCont
import Theorems.hex_38.hex_92.Thm_AvramDividend_Classical_avram_a07_gaussian_real_horizon_predictable_quadratic_L2_rate
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Analysis.Calculus.ContDiff.Defs
import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_56.hex_1c.Def_AvramDividend_Classical_DividendStrategy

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
  TendstoInMeasure P Q atTop (fun _ => 0) := by 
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
  have hc₁ : ContinuousOn (iteratedDeriv 2 v) (Ioo a b) := by
    have hWithin : ContinuousOn (iteratedDerivWithin 2 v (Ioo a b)) (Ioo a b) :=
      hv.continuousOn_iteratedDerivWithin (by norm_num) isOpen_Ioo.uniqueDiffOn
    apply hWithin.congr
    intro y hy
    exact (iteratedDerivWithin_of_isOpen isOpen_Ioo hy).symm
  obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn (hc₁.mono hband)
  let B := Real.exp (|q| * (T : ℝ)) * max K 0
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hv₁ : Continuous (fun y : ℝ => iteratedDeriv 2 v (clamp y)) := by
    apply continuous_iff_continuousAt.mpr
    intro y
    exact (hc₁.continuousAt (isOpen_Ioo.mem_nhds (hband (hclamp y)))).comp
      ((continuous_const.max (continuous_const.min continuous_id)).continuousAt)
  have hpost (t : ℝ≥0) : Measurable[𝓕.rightCont t] (post t) := by
    convert (avram_wave3_04_postPaymentReserve_stronglyAdapted_rightCont X x D hD t).measurable using 1
    funext ω
    dsimp [post, pre, jump, riskProcess]
    ring
  have hAdapt (j i : ℕ) : Measurable[𝓕.rightCont (left j i)] (H j i) := by
    have hmask : MeasurableSet[𝓕.rightCont (left j i)]
        {ω | ρ ω ≤ left j i} := by
      convert hStop (left j i) using 1
      ext ω
      exact (WithTop.coe_le_coe (α := ℝ≥0)).symm
    exact Measurable.ite hmask measurable_const
      ((measurable_const.mul (hv₁.measurable.comp (hpost _))).div_const 2)
  have hWeight (j i : ℕ) (ω : Ω) : |H j i ω| ≤ B := by
    by_cases hh : ρ ω ≤ left j i
    · simpa [H, hh] using hB
    · have ht : (left j i : ℝ) ≤ (T : ℝ) :=
        NNReal.coe_le_coe.mpr ((lt_of_not_ge hh).le.trans (hBound ω))
      have he : Real.exp (-(q * (left j i : ℝ))) ≤ Real.exp (|q| * (T : ℝ)) := by
        apply Real.exp_le_exp.mpr
        calc
          -(q * (left j i : ℝ)) = (-q) * (left j i : ℝ) := by ring
          _ ≤ |q| * (left j i : ℝ) := mul_le_mul_of_nonneg_right
            (neg_le_abs q) (NNReal.coe_nonneg _)
          _ ≤ _ := mul_le_mul_of_nonneg_left ht (abs_nonneg _)
      have hder : |iteratedDeriv 2 v (clamp (post (left j i) ω))| ≤ max K 0 :=
        (by simpa [Real.norm_eq_abs] using hK _ (hclamp (post (left j i) ω)) :
          |iteratedDeriv 2 v (clamp (post (left j i) ω))| ≤ K).trans (le_max_left _ _)
      rw [show H j i ω = Real.exp (-(q * (left j i : ℝ))) *
        iteratedDeriv 2 v (clamp (post (left j i) ω)) / 2 by simp [H, E, hh]]
      rw [abs_div, abs_mul, abs_of_pos (Real.exp_pos _)]
      norm_num
      have hmul := mul_le_mul he hder (abs_nonneg _) (Real.exp_pos _).le
      dsimp [B]
      linarith [mul_nonneg (Real.exp_pos (|q| * (T : ℝ))).le (le_max_right K 0)]
  have hσ := avram_gauss_endpoint_sigma_pos_of_zero_nu_unbounded X hν hBV
  have hh := avram_a07_gaussian_real_horizon_predictable_quadratic_L2_rate
    X hν hσ T H B hB hWeight hAdapt
  have hRate (j : ℕ) : Integrable (fun ω => (Q j ω)^2) P ∧
      (∫ ω, (Q j ω)^2 ∂P) ≤ 8*B^2*X.σ^4*(T : ℝ)^2 / ((j : ℝ)+1) := by
    have hEq : Q j = fun ω => ∑ i ∈ Finset.range (j+1), H j i ω *
        ((X.X (left j (i+1)) ω - X.X (left j i) ω -
          (step j : ℝ)*X.c)^2 - (step j : ℝ)*X.σ^2) := by
      funext ω
      apply Finset.sum_congr rfl
      intro i hi
      have hnext : left j (i+1) = left j i + step j := by
        dsimp [left]
        push_cast
        ring
      dsimp [Q, R]
      rw [hnext]
      push_cast
      ring
    rw [hEq]
    exact hh j
  apply a07_square_to_probability P Q (fun j => (hRate j).1)
  have hlim : Tendsto (fun j : ℕ => 8*B^2*X.σ^4*(T : ℝ)^2 / ((j : ℝ)+1)) atTop (𝓝 0) := by
    simpa [Function.comp_def, Nat.cast_add] using
      ((tendsto_const_div_atTop_nhds_zero_nat (8*B^2*X.σ^4*(T : ℝ)^2)).comp
        (tendsto_add_atTop_nat 1))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim
    (fun j => integral_nonneg fun ω => sq_nonneg _) (fun j => (hRate j).2)
