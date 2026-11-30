-- Prove2me | solution 1 for AvramDividend.Classical.avram_a07_gaussian_stopped_mesh_frozen_taylor_error
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T11:21:14.916158+00:00
-- url     : https://prove2.me/submissions/f0d59e81-0f6f-4618-a776-c953e1b0b068

import Theorems.hex_b2.hex_b8.Thm_AvramDividend_Classical_avram_a07_gaussian_stopped_mesh_centered_quadratic_probability
import Theorems.hex_8b.hex_bb.Thm_AvramDividend_Classical_avram_a07_gaussian_stopped_mesh_taylor_after_quadratic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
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
  TendstoInMeasure P (fun j ω => Driver j ω - S j ω - Drift j ω) atTop (fun _ => 0) := by 
  classical
  intro pre jump post toll paid finish driftTerm clamp R step left weight S residual
  intro g Y E Z Pay Drift Driver
  let H : ℕ → ℕ → Ω → ℝ := fun j i ω =>
    if ρ ω ≤ left j i then 0 else
      E (left j i) * iteratedDeriv 2 v (clamp (post (left j i) ω)) / 2
  let Q : ℕ → Ω → ℝ := fun j ω => ∑ i ∈ Finset.range (j+1),
    H j i ω * ((R (left j (i+1)) ω - R (left j i) ω)^2 -
      (step j : ℝ) * X.σ^2)
  let Err : ℕ → Ω → ℝ := fun j ω => Driver j ω - S j ω - Drift j ω - Q j ω
  have hQ : TendstoInMeasure P Q atTop (fun _ => 0) :=
    avram_a07_gaussian_stopped_mesh_centered_quadratic_probability
      X hX hBV hν q v a b l u hal hub hv x D hD ρ T hStop hBound hInitial hActive hTerminal
  have hErr : TendstoInMeasure P Err atTop (fun _ => 0) :=
    avram_a07_gaussian_stopped_mesh_taylor_after_quadratic
      X hX hBV hν q v a b l u hal hub hv x D hD ρ T hStop hBound hInitial hActive hTerminal
  have h := a07_prob_add hErr hQ
  refine TendstoInMeasure.congr (fun j => Eventually.of_forall fun ω => ?_) ?_ h
  · dsimp [Err]
    ring
  · exact Eventually.of_forall fun _ => by norm_num
