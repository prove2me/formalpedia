-- Prove2me | solution 1 for Chemotaxis.Paper1.weighted_Psi_deriv_l2_bound
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:11:49.635872+00:00
-- url     : https://prove2.me/submissions/3b8e0e6d-6500-4d33-827d-f5f91d7d7ee7

import Definitions.hex_6f.hex_49.Def_Chemotaxis_PDE_Interval_LeibnizRule
import Definitions.hex_e3.hex_4e.Def_Chemotaxis_Paper1_Lemma53Full
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.Order.LiminfLimsup

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper1
namespace Chemotaxis.PDE
open MeasureTheory Filter Topology Real Set
noncomputable section
theorem Psi_hasDerivAt_general {u : ℝ → ℝ} {l mu : ℝ}
    (hl : 0 < l) (_hmu : 0 < mu) (hu : IsCUnifBdd u) (x : ℝ) :
    ∃ f', HasDerivAt (fun z => Psi u l mu z) f' x := by
  exact ⟨_, (hasDerivAt_integral_exp_neg_mul_abs_sub_general
    (Real.sqrt_pos.mpr hl) hu x).const_mul (mu / (2 * Real.sqrt l))⟩
theorem Psi_differentiable {u : ℝ → ℝ} {l mu : ℝ}
    (hl : 0 < l) (hmu : 0 < mu) (hu : IsCUnifBdd u) :
    Differentiable ℝ (fun z => Psi u l mu z) := by
  intro x
  obtain ⟨f', hf'⟩ := Psi_hasDerivAt_general hl hmu hu x
  exact hf'.differentiableAt
end
end Chemotaxis.PDE
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
noncomputable section
namespace Chemotaxis.Paper1
lemma leftExpMarkovKernel_measurable (a : ℝ) :
    Measurable (Function.uncurry (leftExpMarkovKernel a)) := by
  unfold leftExpMarkovKernel Function.uncurry
  refine Measurable.ite (measurableSet_lt measurable_snd measurable_fst) ?_ measurable_const
  fun_prop
lemma leftExpMarkovKernel_nonneg {a : ℝ} (ha : 0 ≤ a) (x y : ℝ) :
    0 ≤ leftExpMarkovKernel a x y := by
  unfold leftExpMarkovKernel
  split_ifs
  · positivity
  · exact le_rfl
lemma leftExpMarkovKernel_row_integrable {a : ℝ} (ha : 0 < a) (x : ℝ) :
    Integrable (leftExpMarkovKernel a x) := by
  let base : ℝ → ℝ := fun y => a * Real.exp (-a * (x - y))
  have hbaseIic : IntegrableOn base (Set.Iic x) := by
    have h := (integrableOn_exp_mul_Iic ha x).const_mul
      (a * Real.exp (-a * x))
    refine MeasureTheory.IntegrableOn.congr_fun h ?_ measurableSet_Iic
    intro y _hy
    dsimp [base]
    rw [show -a * (x - y) = -a * x + a * y by ring, Real.exp_add]
    ring
  have hbaseIio : IntegrableOn base (Set.Iio x) :=
    hbaseIic.mono_set Set.Iio_subset_Iic_self
  have hind := hbaseIio.integrable_indicator measurableSet_Iio
  have hfun : leftExpMarkovKernel a x = (Set.Iio x).indicator base := by
    funext y
    simp [leftExpMarkovKernel, base, Set.indicator]
  rw [hfun]
  exact hind
lemma leftExpMarkovKernel_row_mass {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∫ y : ℝ, leftExpMarkovKernel a x y = 1 := by
  let base : ℝ → ℝ := fun y => a * Real.exp (-a * (x - y))
  have hfun : leftExpMarkovKernel a x = (Set.Iio x).indicator base := by
    funext y
    simp [leftExpMarkovKernel, base, Set.indicator]
  rw [hfun, integral_indicator measurableSet_Iio,
    ← MeasureTheory.integral_Iic_eq_integral_Iio]
  have heq : base = fun y => (a * Real.exp (-a * x)) * Real.exp (a * y) := by
    funext y
    dsimp [base]
    rw [show -a * (x - y) = -a * x + a * y by ring, Real.exp_add]
    ring
  rw [heq, integral_const_mul, integral_exp_mul_Iic ha]
  field_simp [ne_of_gt ha, Real.exp_ne_zero]
  rw [← Real.exp_add]
  simp
lemma leftExpMarkovKernel_col_integrable {a : ℝ} (ha : 0 < a) (y : ℝ) :
    Integrable (fun x => leftExpMarkovKernel a x y) := by
  let base : ℝ → ℝ := fun x => a * Real.exp (-a * (x - y))
  have hbaseIoi : IntegrableOn base (Set.Ioi y) := by
    have hneg : -a < 0 := neg_neg_iff_pos.mpr ha
    have h := (integrableOn_exp_mul_Ioi hneg y).const_mul
      (a * Real.exp (a * y))
    refine MeasureTheory.IntegrableOn.congr_fun h ?_ measurableSet_Ioi
    intro x _hx
    dsimp [base]
    rw [show -a * (x - y) = a * y + -a * x by ring, Real.exp_add]
    ring
  have hind := hbaseIoi.integrable_indicator measurableSet_Ioi
  have hfun : (fun x => leftExpMarkovKernel a x y) =
      (Set.Ioi y).indicator base := by
    funext x
    simp [leftExpMarkovKernel, base, Set.indicator]
  rw [hfun]
  exact hind
lemma leftExpMarkovKernel_col_mass {a : ℝ} (ha : 0 < a) (y : ℝ) :
    ∫ x : ℝ, leftExpMarkovKernel a x y = 1 := by
  let base : ℝ → ℝ := fun x => a * Real.exp (-a * (x - y))
  have hfun : (fun x => leftExpMarkovKernel a x y) =
      (Set.Ioi y).indicator base := by
    funext x
    simp [leftExpMarkovKernel, base, Set.indicator]
  rw [hfun, integral_indicator measurableSet_Ioi]
  have heq : base = fun x => (a * Real.exp (a * y)) * Real.exp (-a * x) := by
    funext x
    dsimp [base]
    rw [show -a * (x - y) = a * y + -a * x by ring, Real.exp_add]
    ring
  have hneg : -a < 0 := neg_neg_iff_pos.mpr ha
  rw [heq, integral_const_mul, integral_exp_mul_Ioi hneg]
  field_simp [ne_of_gt ha, Real.exp_ne_zero]
  rw [← Real.exp_add]
  simp
lemma rightExpMarkovKernel_measurable (a : ℝ) :
    Measurable (Function.uncurry (rightExpMarkovKernel a)) := by
  have hsimpa := (leftExpMarkovKernel_measurable a).comp measurable_swap
  exact hsimpa
theorem leftExpMarkovKernel_l2_contraction
    {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq_meas : Measurable q) (hq_sq : Integrable (fun y => q y ^ 2)) :
    Integrable
        (fun x => (∫ y : ℝ, leftExpMarkovKernel a x y * |q y|) ^ 2) ∧
      (∫ x : ℝ, (∫ y : ℝ, leftExpMarkovKernel a x y * |q y|) ^ 2) ≤
        ∫ y : ℝ, q y ^ 2 := by
  exact markovKernel_l2_contraction (leftExpMarkovKernel a) q
    (leftExpMarkovKernel_measurable a)
    (leftExpMarkovKernel_nonneg ha.le)
    (leftExpMarkovKernel_row_integrable ha)
    (leftExpMarkovKernel_row_mass ha)
    (leftExpMarkovKernel_col_integrable ha)
    (leftExpMarkovKernel_col_mass ha)
    hq_meas hq_sq
theorem rightExpMarkovKernel_l2_contraction
    {a : ℝ} (ha : 0 < a) {q : ℝ → ℝ}
    (hq_meas : Measurable q) (hq_sq : Integrable (fun y => q y ^ 2)) :
    Integrable
        (fun x => (∫ y : ℝ, rightExpMarkovKernel a x y * |q y|) ^ 2) ∧
      (∫ x : ℝ, (∫ y : ℝ, rightExpMarkovKernel a x y * |q y|) ^ 2) ≤
        ∫ y : ℝ, q y ^ 2 := by
  exact markovKernel_l2_contraction (rightExpMarkovKernel a) q
    (rightExpMarkovKernel_measurable a)
    (fun x y => leftExpMarkovKernel_nonneg ha.le y x)
    (leftExpMarkovKernel_col_integrable ha)
    (leftExpMarkovKernel_col_mass ha)
    (leftExpMarkovKernel_row_integrable ha)
    (leftExpMarkovKernel_row_mass ha)
    hq_meas hq_sq
/-- The kernel splitting formula does not need a sign assumption on the
source.  The older public lemma carries such an assumption although its proof
never uses it; this signed version exposes the actual analytic statement. -/
theorem Psi_kernel_splitting_signed {u : ℝ → ℝ}
    (hu : IsCUnifBdd u) (x : ℝ) :
    Psi u 1 1 x =
      1 / 2 * (Real.exp (-1 * x) *
          (∫ y in Set.Iic x, Real.exp (1 * y) * u y) +
        Real.exp (1 * x) *
          (∫ y in Set.Ioi x, Real.exp (-1 * y) * u y)) := by
  let A : ℝ :=
    Real.exp (-1 * x) * (∫ y in Set.Iic x, Real.exp (1 * y) * u y)
  let B : ℝ :=
    Real.exp (1 * x) * (∫ y in Set.Ioi x, Real.exp (-1 * y) * u y)
  obtain ⟨M, hMbound⟩ := hu.2
  have hM_nonneg : 0 ≤ M := le_trans (abs_nonneg (u 0)) (hMbound 0)
  have hiu : Integrable
      (fun y : ℝ => Real.exp (-Real.sqrt (1 : ℝ) * |x - y|) * u y) :=
    psi_kernel_mul_bounded_integrable (by norm_num : (0 : ℝ) < 1)
      hM_nonneg hMbound x hu.1.aestronglyMeasurable
  have hkernel_split :
      (∫ y : ℝ, Real.exp (-Real.sqrt (1 : ℝ) * |x - y|) * u y) = A + B := by
    have hsplit :=
      MeasureTheory.integral_add_compl (s := Set.Iic x) measurableSet_Iic hiu
    simp only [Set.compl_Iic] at hsplit
    have hleft :
        ∫ y in Set.Iic x,
            Real.exp (-Real.sqrt (1 : ℝ) * |x - y|) * u y = A := by
      have hleft_eq : Set.EqOn
          (fun y : ℝ => Real.exp (-Real.sqrt (1 : ℝ) * |x - y|) * u y)
          (fun y : ℝ => Real.exp (-1 * x) * (Real.exp (1 * y) * u y))
          (Set.Iic x) := by
        intro y hy
        have hyx : y ≤ x := by simpa using hy
        change Real.exp (-Real.sqrt (1 : ℝ) * |x - y|) * u y =
          Real.exp (-1 * x) * (Real.exp (1 * y) * u y)
        rw [Real.sqrt_one, abs_of_nonneg (sub_nonneg.mpr hyx),
          show -1 * (x - y) = -1 * x + 1 * y by ring, Real.exp_add]
        ring
      calc
        ∫ y in Set.Iic x,
              Real.exp (-Real.sqrt (1 : ℝ) * |x - y|) * u y =
            ∫ y in Set.Iic x,
              Real.exp (-1 * x) * (Real.exp (1 * y) * u y) := by
          exact MeasureTheory.setIntegral_congr_fun measurableSet_Iic hleft_eq
        _ = Real.exp (-1 * x) *
              ∫ y in Set.Iic x, Real.exp (1 * y) * u y := by
          rw [integral_const_mul]
        _ = A := rfl
    have hright :
        ∫ y in Set.Ioi x,
            Real.exp (-Real.sqrt (1 : ℝ) * |x - y|) * u y = B := by
      have hright_eq : Set.EqOn
          (fun y : ℝ => Real.exp (-Real.sqrt (1 : ℝ) * |x - y|) * u y)
          (fun y : ℝ => Real.exp (1 * x) * (Real.exp (-1 * y) * u y))
          (Set.Ioi x) := by
        intro y hy
        have hxy : x < y := by simpa using hy
        change Real.exp (-Real.sqrt (1 : ℝ) * |x - y|) * u y =
          Real.exp (1 * x) * (Real.exp (-1 * y) * u y)
        rw [Real.sqrt_one, abs_of_nonpos (sub_nonpos.mpr (le_of_lt hxy)),
          show -1 * -(x - y) = 1 * x + -1 * y by ring, Real.exp_add]
        ring
      calc
        ∫ y in Set.Ioi x,
              Real.exp (-Real.sqrt (1 : ℝ) * |x - y|) * u y =
            ∫ y in Set.Ioi x,
              Real.exp (1 * x) * (Real.exp (-1 * y) * u y) := by
          exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hright_eq
        _ = Real.exp (1 * x) *
              ∫ y in Set.Ioi x, Real.exp (-1 * y) * u y := by
          rw [integral_const_mul]
        _ = B := rfl
    calc
      ∫ y : ℝ, Real.exp (-Real.sqrt (1 : ℝ) * |x - y|) * u y =
          (∫ y in Set.Iic x,
              Real.exp (-Real.sqrt (1 : ℝ) * |x - y|) * u y) +
            ∫ y in Set.Ioi x,
              Real.exp (-Real.sqrt (1 : ℝ) * |x - y|) * u y := hsplit.symm
      _ = A + B := by rw [hleft, hright]
  unfold Psi
  rw [hkernel_split]
  dsimp only [A, B]
  simp only [Real.sqrt_one]
  ring
lemma leftExpMarkovKernel_weighted_source_integral
    (eta x : ℝ) (s : ℝ → ℝ) :
    (∫ y : ℝ, leftExpMarkovKernel (1 - eta) x y *
        (Real.exp (eta * y) * s y)) =
      (1 - eta) * Real.exp (-(1 - eta) * x) *
        ∫ y in Set.Iic x, Real.exp (1 * y) * s y := by
  let base : ℝ → ℝ := fun y =>
    (1 - eta) * Real.exp (-(1 - eta) * (x - y)) *
      (Real.exp (eta * y) * s y)
  have hfun : (fun y => leftExpMarkovKernel (1 - eta) x y *
      (Real.exp (eta * y) * s y)) = (Set.Iio x).indicator base := by
    funext y
    simp [leftExpMarkovKernel, base, Set.indicator]
  rw [hfun, integral_indicator measurableSet_Iio,
    ← MeasureTheory.integral_Iic_eq_integral_Iio]
  have heq : base = fun y =>
      ((1 - eta) * Real.exp (-(1 - eta) * x)) *
        (Real.exp (1 * y) * s y) := by
    funext y
    dsimp [base]
    rw [show -(1 - eta) * (x - y) =
        -(1 - eta) * x + (1 - eta) * y by ring, Real.exp_add]
    calc
      (1 - eta) *
          (Real.exp (-(1 - eta) * x) * Real.exp ((1 - eta) * y)) *
          (Real.exp (eta * y) * s y) =
          ((1 - eta) * Real.exp (-(1 - eta) * x)) *
            ((Real.exp ((1 - eta) * y) * Real.exp (eta * y)) * s y) := by
        ring
      _ = ((1 - eta) * Real.exp (-(1 - eta) * x)) *
            (Real.exp (1 * y) * s y) := by
        rw [← Real.exp_add]
        congr 3
        ring
  rw [heq, integral_const_mul]
lemma rightExpMarkovKernel_weighted_source_integral
    (eta x : ℝ) (s : ℝ → ℝ) :
    (∫ y : ℝ, rightExpMarkovKernel (1 + eta) x y *
        (Real.exp (eta * y) * s y)) =
      (1 + eta) * Real.exp ((1 + eta) * x) *
        ∫ y in Set.Ioi x, Real.exp (-1 * y) * s y := by
  let base : ℝ → ℝ := fun y =>
    (1 + eta) * Real.exp (-(1 + eta) * (y - x)) *
      (Real.exp (eta * y) * s y)
  have hfun : (fun y => rightExpMarkovKernel (1 + eta) x y *
      (Real.exp (eta * y) * s y)) = (Set.Ioi x).indicator base := by
    funext y
    simp [rightExpMarkovKernel, leftExpMarkovKernel, base, Set.indicator]
  rw [hfun, integral_indicator measurableSet_Ioi]
  have heq : base = fun y =>
      ((1 + eta) * Real.exp ((1 + eta) * x)) *
        (Real.exp (-1 * y) * s y) := by
    funext y
    dsimp [base]
    rw [show -(1 + eta) * (y - x) =
        (1 + eta) * x + -(1 + eta) * y by ring, Real.exp_add]
    calc
      (1 + eta) *
          (Real.exp ((1 + eta) * x) * Real.exp (-(1 + eta) * y)) *
          (Real.exp (eta * y) * s y) =
          ((1 + eta) * Real.exp ((1 + eta) * x)) *
            ((Real.exp (-(1 + eta) * y) * Real.exp (eta * y)) * s y) := by
        ring
      _ = ((1 + eta) * Real.exp ((1 + eta) * x)) *
            (Real.exp (-1 * y) * s y) := by
        rw [← Real.exp_add]
        congr 3
        ring
  rw [heq, integral_const_mul]
/-- Exact conjugated derivative formula.  The two pieces are normalized
one-sided exponential probability kernels, so each is an `L²` contraction. -/
theorem weighted_Psi_deriv_eq_markov
    (eta : ℝ) {s : ℝ → ℝ} (hs : IsCUnifBdd s) (x : ℝ) :
    deriv (fun z => Real.exp (eta * z) * Psi s 1 1 z) x =
      -(1 / 2 : ℝ) *
          (∫ y : ℝ, leftExpMarkovKernel (1 - eta) x y *
            (Real.exp (eta * y) * s y)) +
        (1 / 2 : ℝ) *
          (∫ y : ℝ, rightExpMarkovKernel (1 + eta) x y *
            (Real.exp (eta * y) * s y)) := by
  let L : ℝ := ∫ y in Set.Iic x, Real.exp (1 * y) * s y
  let R : ℝ := ∫ y in Set.Ioi x, Real.exp (-1 * y) * s y
  have hexp : HasDerivAt (fun z : ℝ => Real.exp (eta * z))
      (eta * Real.exp (eta * x)) x := by
    simpa only [id_eq, mul_one, one_mul, mul_comm] using
      (((hasDerivAt_id x).const_mul eta).exp)
  have hpsiDiff : DifferentiableAt ℝ (fun z => Psi s 1 1 z) x :=
    (Psi_differentiable one_pos one_pos hs) x
  have hprod := hexp.mul hpsiDiff.hasDerivAt
  have hprod_deriv :
      deriv (fun z => Real.exp (eta * z) * Psi s 1 1 z) x =
        eta * Real.exp (eta * x) * Psi s 1 1 x +
          Real.exp (eta * x) * deriv (fun z => Psi s 1 1 z) x := by
    exact hprod.deriv
  have hpsi := Psi_kernel_splitting_signed hs x
  have hpsi' := Psi_derivative_formula_general
    (u := s) (l := 1) (mu := 1) one_pos one_pos hs x
  simp only [Real.sqrt_one] at hpsi'
  have hexp_left : Real.exp (eta * x) * Real.exp (-1 * x) =
      Real.exp ((eta - 1) * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hexp_right : Real.exp (eta * x) * Real.exp (1 * x) =
      Real.exp ((eta + 1) * x) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hderLR :
      deriv (fun z => Real.exp (eta * z) * Psi s 1 1 z) x =
        ((eta - 1) / 2) * Real.exp ((eta - 1) * x) * L +
          ((eta + 1) / 2) * Real.exp ((eta + 1) * x) * R := by
    rw [hprod_deriv, hpsi, hpsi']
    dsimp only [L, R]
    rw [← hexp_left, ← hexp_right]
    ring
  rw [hderLR,
    leftExpMarkovKernel_weighted_source_integral eta x s,
    rightExpMarkovKernel_weighted_source_integral eta x s]
  rw [show -(1 - eta) * x = (eta - 1) * x by ring,
    show (1 + eta) * x = (eta + 1) * x by ring]
  ring
end Chemotaxis.Paper1
end
end

open Chemotaxis.PDE
open Chemotaxis.Paper1
open Filter Topology MeasureTheory
open Chemotaxis

theorem solution
    {eta : ℝ} (heta_pos : 0 < eta) (heta_one : eta < 1)
    {s : ℝ → ℝ} (hs : IsCUnifBdd s)
    (hq_sq : Integrable
      (fun y => (Real.exp (eta * y) * s y) ^ 2)) :
    Integrable
        (fun x =>
          |deriv (fun z => Real.exp (eta * z) * Psi s 1 1 z) x| ^ 2) ∧
      (∫ x : ℝ,
          |deriv (fun z => Real.exp (eta * z) * Psi s 1 1 z) x| ^ 2) ≤
        ∫ y : ℝ, (Real.exp (eta * y) * s y) ^ 2 := by
  have ha : 0 < 1 - eta := sub_pos.mpr heta_one
  have hb : 0 < 1 + eta := by linarith
  let q : ℝ → ℝ := fun y => Real.exp (eta * y) * s y
  let A : ℝ → ℝ := fun x =>
    ∫ y : ℝ, leftExpMarkovKernel (1 - eta) x y * q y
  let B : ℝ → ℝ := fun x =>
    ∫ y : ℝ, rightExpMarkovKernel (1 + eta) x y * q y
  let AL : ℝ → ℝ := fun x =>
    ∫ y : ℝ, leftExpMarkovKernel (1 - eta) x y * |q y|
  let BR : ℝ → ℝ := fun x =>
    ∫ y : ℝ, rightExpMarkovKernel (1 + eta) x y * |q y|
  have hq_meas : Measurable q := by
    dsimp [q]
    exact ((by fun_prop : Continuous fun y : ℝ => Real.exp (eta * y)).mul hs.1).measurable
  have hAL_contract := leftExpMarkovKernel_l2_contraction ha hq_meas hq_sq
  have hBR_contract := rightExpMarkovKernel_l2_contraction hb hq_meas hq_sq
  have hAL_sq_int : Integrable (fun x => AL x ^ 2) := by
    simpa [AL] using hAL_contract.1
  have hBR_sq_int : Integrable (fun x => BR x ^ 2) := by
    simpa [BR] using hBR_contract.1
  have hAL_sq_le : (∫ x : ℝ, AL x ^ 2) ≤ ∫ y : ℝ, q y ^ 2 := by
    simpa [AL] using hAL_contract.2
  have hBR_sq_le : (∫ x : ℝ, BR x ^ 2) ≤ ∫ y : ℝ, q y ^ 2 := by
    simpa [BR] using hBR_contract.2
  have hA_strong : StronglyMeasurable A := by
    apply StronglyMeasurable.integral_prod_right
    have hmeas : Measurable (Function.uncurry
        (fun x y => leftExpMarkovKernel (1 - eta) x y * q y)) :=
      (leftExpMarkovKernel_measurable (1 - eta)).mul
        (hq_meas.comp measurable_snd)
    exact hmeas.stronglyMeasurable
  have hB_strong : StronglyMeasurable B := by
    apply StronglyMeasurable.integral_prod_right
    have hmeas : Measurable (Function.uncurry
        (fun x y => rightExpMarkovKernel (1 + eta) x y * q y)) :=
      (rightExpMarkovKernel_measurable (1 + eta)).mul
        (hq_meas.comp measurable_snd)
    exact hmeas.stronglyMeasurable
  have hA_abs : ∀ x, |A x| ≤ AL x := by
    intro x
    calc
      |A x| = ‖∫ y : ℝ, leftExpMarkovKernel (1 - eta) x y * q y‖ := by
        rw [Real.norm_eq_abs]
      _ ≤ ∫ y : ℝ, ‖leftExpMarkovKernel (1 - eta) x y * q y‖ :=
        norm_integral_le_integral_norm _
      _ = AL x := by
        dsimp [AL]
        apply integral_congr_ae
        filter_upwards with y
        rw [abs_mul,
          abs_of_nonneg (leftExpMarkovKernel_nonneg ha.le x y)]
  have hB_abs : ∀ x, |B x| ≤ BR x := by
    intro x
    calc
      |B x| = ‖∫ y : ℝ, rightExpMarkovKernel (1 + eta) x y * q y‖ := by
        rw [Real.norm_eq_abs]
      _ ≤ ∫ y : ℝ, ‖rightExpMarkovKernel (1 + eta) x y * q y‖ :=
        norm_integral_le_integral_norm _
      _ = BR x := by
        dsimp [BR]
        apply integral_congr_ae
        filter_upwards with y
        rw [abs_mul]
        have hK : 0 ≤ rightExpMarkovKernel (1 + eta) x y :=
          leftExpMarkovKernel_nonneg hb.le y x
        rw [abs_of_nonneg hK]
  have hder_eq : ∀ x,
      deriv (fun z => Real.exp (eta * z) * Psi s 1 1 z) x =
        -(1 / 2 : ℝ) * A x + (1 / 2 : ℝ) * B x := by
    intro x
    simpa [A, B, q] using weighted_Psi_deriv_eq_markov eta hs x
  have hder_strong : AEStronglyMeasurable
      (fun x => deriv (fun z => Real.exp (eta * z) * Psi s 1 1 z) x) := by
    have hR : StronglyMeasurable
        (fun x => -(1 / 2 : ℝ) * A x + (1 / 2 : ℝ) * B x) :=
      (hA_strong.const_mul _).add (hB_strong.const_mul _)
    exact hR.aestronglyMeasurable.congr
      (Filter.Eventually.of_forall fun x => (hder_eq x).symm)
  have hAL_nonneg : ∀ x, 0 ≤ AL x := fun x => by
    dsimp [AL]
    exact integral_nonneg fun y =>
      mul_nonneg (leftExpMarkovKernel_nonneg ha.le x y) (abs_nonneg _)
  have hBR_nonneg : ∀ x, 0 ≤ BR x := fun x => by
    dsimp [BR]
    exact integral_nonneg fun y =>
      mul_nonneg (leftExpMarkovKernel_nonneg hb.le y x) (abs_nonneg _)
  have hpoint : ∀ x,
      |deriv (fun z => Real.exp (eta * z) * Psi s 1 1 z) x| ^ 2 ≤
        (1 / 2 : ℝ) * AL x ^ 2 + (1 / 2 : ℝ) * BR x ^ 2 := by
    intro x
    have habs :
        |deriv (fun z => Real.exp (eta * z) * Psi s 1 1 z) x| ≤
          (AL x + BR x) / 2 := by
      rw [hder_eq x]
      calc
        |-(1 / 2 : ℝ) * A x + (1 / 2 : ℝ) * B x| ≤
            |-(1 / 2 : ℝ) * A x| + |(1 / 2 : ℝ) * B x| := abs_add_le _ _
        _ = (1 / 2 : ℝ) * |A x| + (1 / 2 : ℝ) * |B x| := by
          rw [abs_mul, abs_mul]
          norm_num
        _ ≤ (1 / 2 : ℝ) * AL x + (1 / 2 : ℝ) * BR x := by
          exact add_le_add
            (mul_le_mul_of_nonneg_left (hA_abs x) (by norm_num))
            (mul_le_mul_of_nonneg_left (hB_abs x) (by norm_num))
        _ = (AL x + BR x) / 2 := by ring
    have hright_nn : 0 ≤ (AL x + BR x) / 2 :=
      div_nonneg (add_nonneg (hAL_nonneg x) (hBR_nonneg x)) (by norm_num)
    have hsquare := (sq_le_sq₀ (abs_nonneg _) hright_nn).mpr habs
    calc
      |deriv (fun z => Real.exp (eta * z) * Psi s 1 1 z) x| ^ 2 ≤
          ((AL x + BR x) / 2) ^ 2 := hsquare
      _ ≤ (1 / 2 : ℝ) * AL x ^ 2 + (1 / 2 : ℝ) * BR x ^ 2 := by
        nlinarith [sq_nonneg (AL x - BR x)]
  have hdom_int : Integrable
      (fun x => (1 / 2 : ℝ) * AL x ^ 2 + (1 / 2 : ℝ) * BR x ^ 2) :=
    (hAL_sq_int.const_mul (1 / 2)).add (hBR_sq_int.const_mul (1 / 2))
  have hder_sq_int : Integrable
      (fun x =>
        |deriv (fun z => Real.exp (eta * z) * Psi s 1 1 z) x| ^ 2) := by
    have hder_sq_meas : AEStronglyMeasurable
        (fun x =>
          |deriv (fun z => Real.exp (eta * z) * Psi s 1 1 z) x| ^ 2) := by
      have hsimpa := hder_strong.norm.pow 2
      simp only [Real.norm_eq_abs] at hsimpa ⊢; exact hsimpa
    refine Integrable.mono' hdom_int hder_sq_meas ?_
    exact Filter.Eventually.of_forall fun x => by
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hpoint x
  refine ⟨hder_sq_int, ?_⟩
  calc
    (∫ x : ℝ,
        |deriv (fun z => Real.exp (eta * z) * Psi s 1 1 z) x| ^ 2) ≤
        ∫ x : ℝ,
          ((1 / 2 : ℝ) * AL x ^ 2 + (1 / 2 : ℝ) * BR x ^ 2) :=
      integral_mono hder_sq_int hdom_int hpoint
    _ = (1 / 2 : ℝ) * (∫ x : ℝ, AL x ^ 2) +
          (1 / 2 : ℝ) * (∫ x : ℝ, BR x ^ 2) := by
      rw [integral_add (hAL_sq_int.const_mul (1 / 2))
        (hBR_sq_int.const_mul (1 / 2)), integral_const_mul,
        integral_const_mul]
    _ ≤ ∫ y : ℝ, q y ^ 2 := by linarith
    _ = ∫ y : ℝ, (Real.exp (eta * y) * s y) ^ 2 := by rfl
