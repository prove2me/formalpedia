-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_gaussian_positive_stieltjes_left_grid_probability_limit
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T10:43:15.446574+00:00
-- url     : https://prove2.me/submissions/3512c594-c01a-4d09-8ace-211482d032a1

import Theorems.hex_16.hex_e9.Thm_AvramDividend_Classical_avram_a07_gaussian_stopped_mesh_payment_quadrature
import Theorems.hex_05.hex_4f.Thm_AvramDividend_Classical_avram_a07_gaussian_stopped_mesh_drift_quadrature
import Theorems.hex_af.hex_c2.Thm_AvramDividend_Classical_avram_a07_gaussian_stopped_mesh_frozen_taylor_error
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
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

/-- Addition is continuous for convergence in measure, by a union bound. -/
private theorem a07_prob_add {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f g : ℕ → Ω → ℝ} {F G : Ω → ℝ}
    (hf : TendstoInMeasure P f atTop F) (hg : TendstoInMeasure P g atTop G) :
    TendstoInMeasure P (fun n ω => f n ω + g n ω) atTop (fun ω => F ω + G ω) := by
  rw [tendstoInMeasure_iff_dist] at hf hg ⊢
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  have ht := (hf (ε/2) hhalf).add (hg (ε/2) hhalf)
  rw [zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => by positivity) (fun n => ?_)
  calc
    _ ≤ P ({ω | ε/2 ≤ dist (f n ω) (F ω)} ∪
        {ω | ε/2 ≤ dist (g n ω) (G ω)}) := by
      apply measure_mono
      intro ω hω
      by_contra hn
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_le] at hn
      change ε ≤ dist (f n ω + g n ω) (F ω + G ω) at hω
      rw [Real.dist_eq] at hω
      simp only [Real.dist_eq] at hn
      have ha := norm_add_le (f n ω - F ω) (g n ω - G ω)
      simp only [Real.norm_eq_abs] at ha
      rw [show f n ω + g n ω - (F ω + G ω) =
        (f n ω - F ω) + (g n ω - G ω) by ring] at hω
      linarith [hn.1, hn.2]
    _ ≤ _ := measure_union_le _ _

/-- Subtraction is continuous for convergence in measure. -/
private theorem a07_prob_sub {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {f g : ℕ → Ω → ℝ} {F G : Ω → ℝ}
    (hf : TendstoInMeasure P f atTop F) (hg : TendstoInMeasure P g atTop G) :
    TendstoInMeasure P (fun n ω => f n ω - g n ω) atTop (fun ω => F ω - G ω) := by
  have hn : TendstoInMeasure P (fun n ω => -g n ω) atTop (fun ω => -G ω) := by
    rw [tendstoInMeasure_iff_dist] at hg ⊢
    intro ε hε
    simpa [dist_neg_neg] using hg ε hε
  simpa only [sub_eq_add_neg] using a07_prob_add hf hn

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
  TendstoInMeasure P S atTop residual := by 
  classical
  intro pre jump post toll paid finish driftTerm clamp R step left weight S residual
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
  let Err : ℕ → Ω → ℝ := fun j ω => Driver j ω - S j ω - Drift j ω
  let End : Ω → ℝ := fun ω => E (ρ ω) * v (finish ω) - v (post 0 ω)
  let Ipay : Ω → ℝ := fun ω =>
    ∫ s in Ioo (0 : ℝ) (ρ ω : ℝ), paid ω s ∂(dividendMeasure D ω)
  let Idrift : Ω → ℝ := fun ω => ∫ s in Ico (0 : ℝ) (ρ ω : ℝ), driftTerm ω s
  have hp : TendstoInMeasure P Pay atTop Ipay :=
    avram_a07_gaussian_stopped_mesh_payment_quadrature
      X hX hBV hν q v a b l u hal hub hv x D hD ρ T hStop hBound hInitial hActive hTerminal
  have hd : TendstoInMeasure P Drift atTop Idrift :=
    avram_a07_gaussian_stopped_mesh_drift_quadrature
      X hX hBV hν q v a b l u hal hub hv x D hD ρ T hStop hBound hInitial hActive hTerminal
  have he : TendstoInMeasure P Err atTop (fun _ => 0) :=
    avram_a07_gaussian_stopped_mesh_frozen_taylor_error
      X hX hBV hν q v a b l u hal hub hv x D hD ρ T hStop hBound hInitial hActive hTerminal
  have hg0 (j : ℕ) (ω : Ω) : g j 0 ω = 0 := by simp [g, left]
  have hg1 (j : ℕ) (ω : Ω) : g j (j+1) ω = ρ ω := by
    have hden : (((j+1 : ℕ) : ℝ≥0)) ≠ 0 := by positivity
    have hleft : left j (j+1) = T := by
      dsimp [left, step]
      rw [mul_comm, div_mul_cancel₀ _ hden]
    simp [g, hleft, min_eq_right (hBound ω)]
  have hY0 (ω : Ω) : Y 0 ω = post 0 ω := by
    by_cases h : ρ ω = 0 <;> simp [Y, finish, h, eq_comm]
  have htel (j : ℕ) (ω : Ω) :
      Driver j ω - Pay j ω = End ω := by
    let V : ℕ → ℝ := fun i => E (g j i ω) * v (Y (g j i ω) ω)
    have hsum : ∀ n, (∑ i ∈ Finset.range n, (V (i+1) - V i)) = V n - V 0 := by
      intro n
      induction n with
      | zero => simp
      | succ n ih => rw [Finset.sum_range_succ, ih]; ring
    dsimp [Driver, Pay]
    rw [← Finset.sum_sub_distrib]
    calc
      _ = ∑ i ∈ Finset.range (j+1), (V (i+1) - V i) := by
        apply Finset.sum_congr rfl
        intro i hi
        dsimp [V]
        ring
      _ = End ω := by
        rw [hsum]
        dsimp [V, End]
        rw [hg0, hg1, hY0]
        simp [Y, E]
  have hc : TendstoInMeasure P (fun (_ : ℕ) ω => End ω) atTop End := by
    rw [tendstoInMeasure_iff_dist]
    intro ε hε
    simpa [not_le_of_gt hε] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ENNReal)) atTop (𝓝 0))
  have hf := a07_prob_add hc hp
  have hh := a07_prob_sub hf hd
  have hk := a07_prob_sub hh he
  apply TendstoInMeasure.congr _ _ hk
  · intro j
    exact Eventually.of_forall (fun ω => by
      dsimp [Err]
      have h := htel j ω
      linarith)
  · exact Eventually.of_forall (fun ω => by dsimp [residual, End, E, Ipay, Idrift]; ring)
