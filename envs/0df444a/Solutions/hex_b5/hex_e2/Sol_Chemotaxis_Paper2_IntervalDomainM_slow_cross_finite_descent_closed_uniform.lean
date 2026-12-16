-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainM.slow_cross_finite_descent_closed_uniform
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-15T22:25:03.529793+00:00
-- url     : https://prove2.me/submissions/8751bdc1-a49d-455b-84b8-22c8c9604a96

import Definitions.hex_43.hex_08.Def_Chemotaxis_Paper2_IntervalDomainMFlux
import Definitions.hex_57.hex_db.Def_Chemotaxis_Paper2_IntervalDomainMLpEnergy
import Definitions.hex_a3.hex_bf.Def_Chemotaxis_Paper2_IntervalDomainMMass
import Definitions.hex_52.hex_bb.Def_Chemotaxis_Paper2_IntervalDomainMSlowLpBound
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Theorems.hex_1d.hex_3e.Thm_Chemotaxis_Paper2_IntervalDomainM_elliptic_descent_estimate
import Theorems.hex_79.hex_11.Thm_Chemotaxis_Paper2_IntervalDomainM_elliptic_log_gradient_bound

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
lemma Theta_beta_pos {beta : ℝ} (hbeta : 0 < beta) :
    0 < Theta_beta beta := by
  unfold Theta_beta
  positivity
lemma Theta_beta_zero :
    Theta_beta 0 = 1 := by
  norm_num [Theta_beta]
lemma Theta_beta_pos_of_nonneg {beta : ℝ} (hbeta : 0 ≤ beta) :
    0 < Theta_beta beta := by
  by_cases hzero : beta = 0
  · subst beta
    rw [Theta_beta_zero]
    norm_num
  · exact Theta_beta_pos (lt_of_le_of_ne hbeta (Ne.symm hzero))
lemma Theta_beta_nonneg {beta : ℝ} (hbeta : 0 ≤ beta) :
    0 ≤ Theta_beta beta := by
  exact (Theta_beta_pos_of_nonneg hbeta).le
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open Filter
open Topology
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainLpMonotonicity
lemma rpow_le_one_add_rpow_of_nonneg_of_le
    {a p q : ℝ} (ha : 0 ≤ a) (hp : 0 ≤ p) (hpq : p ≤ q) :
    a ^ p ≤ a ^ q + 1 := by
  by_cases ha_le_one : a ≤ 1
  · have hle_one : a ^ p ≤ 1 := Real.rpow_le_one ha ha_le_one hp
    have hq_nonneg : 0 ≤ a ^ q := Real.rpow_nonneg ha q
    linarith
  · have hone_le : 1 ≤ a := le_of_not_ge ha_le_one
    have hpq_pow : a ^ p ≤ a ^ q :=
      Real.rpow_le_rpow_of_exponent_le hone_le hpq
    linarith
end Chemotaxis.Paper2.IntervalDomainLpMonotonicity
end
end

section
open MeasureTheory
open scoped Topology
namespace Chemotaxis.Paper2
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis.Paper2.IntervalDomainLpMonotonicity
open Chemotaxis.IntervalFullKernelRegularity
/-- Continuity of `deriv (lift f)` on the closed `[0,1]` from closed-`C²` and the
genuine endpoint Neumann values `derivWithin (lift f) [0,1] {0,1} = 0`. -/
theorem deriv_intervalDomainLift_continuousOn_Icc_of_regularity
    {f : intervalDomainPoint → ℝ}
    (hf : ContDiffOn ℝ 2 (intervalDomainLift f) (Set.Icc (0 : ℝ) 1))
    (hdw0 : derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) 0 = 0)
    (hdw1 : derivWithin (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) 1 = 0) :
    ContinuousOn (deriv (intervalDomainLift f)) (Set.Icc (0:ℝ) 1) := by
  refine (continuousOn_derivWithin_of_contDiffOn_two hf).congr ?_
  intro x hx
  rcases eq_or_lt_of_le hx.1 with hx0 | hx0
  · rw [← hx0, deriv_intervalDomainLift_eq_zero_at_zero, hdw0]
  · rcases eq_or_lt_of_le hx.2 with hx1 | hx1
    · rw [hx1, deriv_intervalDomainLift_eq_zero_at_one, hdw1]
    · exact deriv_eq_derivWithin_interior ⟨hx0, hx1⟩
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
theorem solution_lift_pos_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) x := by
  intro x hx
  exact (u_pos hsol ht.1 ht.2 ⟨x, hx⟩).trans_eq
    (intervalDomainLift_apply_of_mem (u t) hx).symm
end
end Chemotaxis.Paper2.IntervalDomainM
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
theorem deriv_v_continuousOn_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    ContinuousOn (deriv (intervalDomainLift (v t))) (Set.Icc (0 : ℝ) 1) := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hV := (hsol.regularity.2.2.2.2.1 t ht).2
  have hdw0 : derivWithin (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) 0 = 0 := by
    let X0 : intervalDomain.Point := ⟨0, ⟨le_rfl, zero_le_one⟩⟩
    have hbd : X0 ∈ intervalDomainM.boundary := Or.inl rfl
    have hN := (hsol.neumann ht.1 ht.2 hbd).2
    have hnormal : derivWithin (intervalDomainLift (v t)) (Set.Ici (0 : ℝ)) 0 = 0 := by
      simpa [intervalDomainM, intervalDomainNormalDeriv, X0] using hN
    have hsets : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 (0 : ℝ)] Set.Ici 0 := by
      filter_upwards [Iio_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
      apply propext
      constructor
      · exact fun h => h.1
      · exact fun h => ⟨h, le_of_lt hy⟩
    rwa [derivWithin_congr_set hsets]
  have hdw1 : derivWithin (intervalDomainLift (v t)) (Set.Icc (0 : ℝ) 1) 1 = 0 := by
    let X1 : intervalDomain.Point := ⟨1, ⟨zero_le_one, le_rfl⟩⟩
    have hbd : X1 ∈ intervalDomainM.boundary := Or.inr rfl
    have hN := (hsol.neumann ht.1 ht.2 hbd).2
    have hnormal : derivWithin (intervalDomainLift (v t)) (Set.Iic (1 : ℝ)) 1 = 0 := by
      simpa [intervalDomainM, intervalDomainNormalDeriv, X1] using hN
    have hsets : (Set.Icc (0 : ℝ) 1 : Set ℝ) =ᶠ[𝓝 (1 : ℝ)] Set.Iic 1 := by
      filter_upwards [Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num)] with y hy
      apply propext
      constructor
      · exact fun h => h.2
      · exact fun h => ⟨le_of_lt hy, h⟩
    rwa [derivWithin_congr_set hsets]
  exact deriv_intervalDomainLift_continuousOn_Icc_of_regularity
    hV.1 hdw0 hdw1
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
theorem descentVGradient_intervalIntegrable
    {p : CM2Params} {T t r eta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable (fun x =>
      intervalDomainLift (u t) x ^ r *
        |deriv (intervalDomainLift (v t)) x| ^ 2 *
        (1 + intervalDomainLift (v t) x) ^ (-eta)) volume 0 1 := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hU := solution_lift_continuousOn_Icc hsol ht
  have hV := (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
  have hdV := deriv_v_continuousOn_Icc hsol ht0 htT
  have hUpos := solution_lift_pos_Icc hsol ht
  have hVnonneg := lift_v_nonneg_Icc hsol ht0 htT
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  exact ((hU.rpow_const (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).mul
    (hdV.abs.pow 2)).mul
    ((continuousOn_const.add hV).rpow_const (fun x hx => Or.inl
      (ne_of_gt (show 0 < 1 + intervalDomainLift (v t) x by
        linarith [hVnonneg x hx]))))
theorem descentMixed_intervalIntegrable
    {p : CM2Params} {T t r beta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    IntervalIntegrable (fun x =>
      intervalDomainLift (u t) x ^ (r - 1) *
        |deriv (intervalDomainLift (u t)) x| *
        |deriv (intervalDomainLift (v t)) x| *
        (1 + intervalDomainLift (v t) x) ^ (-beta)) volume 0 1 := by
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hU2 := (hsol.regularity.2.2.2.2.1 t ht).1.1
  have hU := hU2.continuousOn
  have hV := (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
  have hdU := (deriv_lift_contDiffOn_one_Icc hU2
    (derivWithin_left_zero hsol ht0 htT u (Or.inl rfl))
    (derivWithin_right_zero hsol ht0 htT u (Or.inl rfl))).continuousOn
  have hdV := deriv_v_continuousOn_Icc hsol ht0 htT
  have hUpos := solution_lift_pos_Icc hsol ht
  have hVnonneg := lift_v_nonneg_Icc hsol ht0 htT
  apply ContinuousOn.intervalIntegrable
  rw [Set.uIcc_of_le zero_le_one]
  exact ((((hU.rpow_const
      (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).mul hdU.abs).mul hdV.abs).mul
    ((continuousOn_const.add hV).rpow_const (fun x hx => Or.inl
      (ne_of_gt (show 0 < 1 + intervalDomainLift (v t) x by
        linarith [hVnonneg x hx])))))
theorem descent_pointwise_young
    {U UX VX B C eps pExp r beta : ℝ}
    (hU : 0 < U) (hB : 0 < B) (heps : 0 < eps) :
    C * (U ^ (r - 1) * |UX| * |VX| * B ^ (-beta)) ≤
      eps * (U ^ (pExp - 2) * |UX| ^ 2) +
        (C ^ 2 / (4 * eps)) *
          (U ^ (2 * r - pExp) * |VX| ^ 2 * B ^ (-(2 * beta))) := by
  let X := U ^ ((pExp - 2) / 2) * |UX|
  let Y := C * U ^ (r - pExp / 2) * |VX| * B ^ (-beta)
  have hyoung : X * Y ≤ eps * X ^ 2 + Y ^ 2 / (4 * eps) := by
    have h4 : 0 < 4 * eps := by positivity
    have hsquare : 0 ≤ (2 * eps * X - Y) ^ 2 / (4 * eps) := by positivity
    have hid : eps * X ^ 2 + Y ^ 2 / (4 * eps) - X * Y =
        (2 * eps * X - Y) ^ 2 / (4 * eps) := by
      field_simp
      ring
    linarith
  have hXY : X * Y = C * (U ^ (r - 1) * |UX| * |VX| * B ^ (-beta)) := by
    dsimp [X, Y]
    have hp : U ^ ((pExp - 2) / 2) * U ^ (r - pExp / 2) = U ^ (r - 1) := by
      rw [← Real.rpow_add hU]
      congr 1
      ring
    rw [show U ^ ((pExp - 2) / 2) * |UX| *
        (C * U ^ (r - pExp / 2) * |VX| * B ^ (-beta)) =
      C * (U ^ ((pExp - 2) / 2) * U ^ (r - pExp / 2)) *
        |UX| * |VX| * B ^ (-beta) by ring, hp]
    ring
  have hX2 : X ^ 2 = U ^ (pExp - 2) * |UX| ^ 2 := by
    dsimp [X]
    rw [mul_pow, ← Real.rpow_mul_natCast hU.le ((pExp - 2) / 2) 2]
    congr 1
    ring_nf
  have hY2 : Y ^ 2 / (4 * eps) =
      (C ^ 2 / (4 * eps)) *
        (U ^ (2 * r - pExp) * |VX| ^ 2 * B ^ (-(2 * beta))) := by
    dsimp [Y]
    have hUpow : (U ^ (r - pExp / 2)) ^ (2 : ℕ) = U ^ (2 * r - pExp) := by
      rw [← Real.rpow_mul_natCast hU.le]
      congr 1
      ring
    have hBpow : (B ^ (-beta)) ^ (2 : ℕ) = B ^ (-(2 * beta)) := by
      rw [← Real.rpow_mul_natCast hB.le]
      congr 1
      ring
    rw [show (C * U ^ (r - pExp / 2) * |VX| * B ^ (-beta)) ^ 2 =
      C ^ 2 * (U ^ (r - pExp / 2)) ^ 2 * |VX| ^ 2 *
        (B ^ (-beta)) ^ 2 by ring, hUpow, hBpow]
    ring
  calc
    C * (U ^ (r - 1) * |UX| * |VX| * B ^ (-beta)) = X * Y := hXY.symm
    _ ≤ eps * X ^ 2 + Y ^ 2 / (4 * eps) := hyoung
    _ = eps * (U ^ (pExp - 2) * |UX| ^ 2) +
        (C ^ 2 / (4 * eps)) *
          (U ^ (2 * r - pExp) * |VX| ^ 2 * B ^ (-(2 * beta))) := by
      rw [hX2, hY2]
theorem descentMixed_young_beta
    {p : CM2Params} {T t pExp r C eps beta : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (heps : 0 < eps) :
    C * descentMixed r beta u v t ≤
      eps * (∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ (pExp - 2) *
          |deriv (intervalDomainLift (u t)) x| ^ 2) +
        (C ^ 2 / (4 * eps)) *
          descentVGradient (2 * r - pExp) (2 * beta) u v t := by
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let V : ℝ → ℝ := intervalDomainLift (v t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hUpos := solution_lift_pos_Icc hsol ht
  have hVnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ V x := by
    simpa [V] using lift_v_nonneg_Icc hsol ht0 htT
  have hDint : IntervalIntegrable (fun x =>
      U x ^ (pExp - 2) * |deriv U x| ^ 2) volume 0 1 := by
    have hU2 := (hsol.regularity.2.2.2.2.1 t ht).1.1
    have hdU := (deriv_lift_contDiffOn_one_Icc hU2
      (derivWithin_left_zero hsol ht0 htT u (Or.inl rfl))
      (derivWithin_right_zero hsol ht0 htT u (Or.inl rfl))).continuousOn
    apply ContinuousOn.intervalIntegrable
    rw [Set.uIcc_of_le zero_le_one]
    exact (hU2.continuousOn.rpow_const
      (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))).mul (hdU.abs.pow 2)
  have hMixInt := descentMixed_intervalIntegrable
    (r := r) (beta := beta) hsol ht0 htT
  have hIInt := descentVGradient_intervalIntegrable
    (r := 2 * r - pExp) (eta := 2 * beta) hsol ht0 htT
  unfold descentMixed descentVGradient
  rw [← intervalIntegral.integral_const_mul]
  rw [← intervalIntegral.integral_const_mul,
    ← intervalIntegral.integral_const_mul]
  have hright : IntervalIntegrable (fun x =>
      eps * (U x ^ (pExp - 2) * |deriv U x| ^ 2) +
        (C ^ 2 / (4 * eps)) *
          (U x ^ (2 * r - pExp) * |deriv V x| ^ 2 *
            (1 + V x) ^ (-(2 * beta)))) volume 0 1 :=
    (hDint.const_mul eps).add (hIInt.const_mul (C ^ 2 / (4 * eps)))
  have hpoint : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      C * (U x ^ (r - 1) * |deriv U x| * |deriv V x| *
        (1 + V x) ^ (-beta)) ≤
      eps * (U x ^ (pExp - 2) * |deriv U x| ^ 2) +
        (C ^ 2 / (4 * eps)) *
          (U x ^ (2 * r - pExp) * |deriv V x| ^ 2 *
            (1 + V x) ^ (-(2 * beta))) := by
    intro x hx
    simpa [mul_assoc] using descent_pointwise_young
      (U := U x) (UX := deriv U x) (VX := deriv V x) (B := 1 + V x)
      (C := C) (eps := eps) (pExp := pExp) (r := r) (beta := beta)
      (hUpos x hx) (by linarith [hVnonneg x hx]) heps
  calc
    _ ≤ ∫ x in (0 : ℝ)..1,
        eps * (U x ^ (pExp - 2) * |deriv U x| ^ 2) +
          (C ^ 2 / (4 * eps)) *
            (U x ^ (2 * r - pExp) * |deriv V x| ^ 2 *
              (1 + V x) ^ (-(2 * beta))) :=
      intervalIntegral.integral_mono_on (by norm_num)
        (hMixInt.const_mul C) hright hpoint
    _ = _ := by
      rw [intervalIntegral.integral_add (hDint.const_mul eps)
        (hIInt.const_mul (C ^ 2 / (4 * eps)))]
theorem descentMixed_young
    {p : CM2Params} {T t pExp r C eps : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (heps : 0 < eps) :
    C * descentMixed r p.β u v t ≤
      eps * (∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ (pExp - 2) *
          |deriv (intervalDomainLift (u t)) x| ^ 2) +
        (C ^ 2 / (4 * eps)) *
          descentVGradient (2 * r - pExp) (2 * p.β) u v t := by
  exact descentMixed_young_beta hsol ht0 htT heps
theorem finite_descent_step
    {p : CM2Params} {T t pExp r C eps : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hbeta : 1 ≤ p.β) (hr : 0 < r) (hrp : r ≤ pExp)
    (hC : 0 ≤ C) (heps : 0 < eps) :
    C * descentVGradient r (2 * p.β) u v t ≤
      eps * (∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ (pExp - 2) *
          |deriv (intervalDomainLift (u t)) x| ^ 2) +
      descentNextCoeff p r C eps *
        descentVGradient (2 * r - pExp) (2 * p.β) u v t +
      descentLowerCoeff p C * ((∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ pExp) + 1) := by
  let Cmix := C * (r / p.β)
  let Cnext := Cmix ^ 2 / (4 * eps)
  let A := C * (p.μ * Theta_beta (p.β - 1) / p.β)
  have hβpos : 0 < p.β := lt_of_lt_of_le zero_lt_one hbeta
  have htheta : 0 ≤ Theta_beta (p.β - 1) :=
    Theta_beta_nonneg (by linarith)
  have hCnext : 0 ≤ Cnext := by dsimp [Cnext]; positivity
  have hA : 0 ≤ A := by
    dsimp [A]
    exact mul_nonneg hC
      (div_nonneg (mul_nonneg p.hμ.le htheta) hβpos.le)
  change C * descentVGradient r (2 * p.β) u v t ≤
    eps * (∫ x in (0 : ℝ)..1,
      intervalDomainLift (u t) x ^ (pExp - 2) *
        |deriv (intervalDomainLift (u t)) x| ^ 2) +
    Cnext * descentVGradient (2 * r - pExp) (2 * p.β) u v t +
    A * ((∫ x in (0 : ℝ)..1,
      intervalDomainLift (u t) x ^ pExp) + 1)
  have hell := elliptic_descent_estimate hsol ht0 htT hbeta hr
  have hmul := mul_le_mul_of_nonneg_left hell hC
  have hyoung := descentMixed_young
    (pExp := pExp) (r := r) (C := Cmix) (eps := eps)
    hsol ht0 htT heps
  have hlower : (∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x ^ r) ≤
      (∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x ^ pExp) + 1 := by
    have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
    have hUpos := solution_lift_pos_Icc hsol ht
    have hr0 := hr.le
    have hrInt : IntervalIntegrable
        (fun x => intervalDomainLift (u t) x ^ r) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      exact (solution_lift_continuousOn_Icc hsol ht).rpow_const
        (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))
    have hpInt : IntervalIntegrable
        (fun x => intervalDomainLift (u t) x ^ pExp) volume 0 1 := by
      apply ContinuousOn.intervalIntegrable
      rw [Set.uIcc_of_le zero_le_one]
      exact (solution_lift_continuousOn_Icc hsol ht).rpow_const
        (fun x hx => Or.inl (ne_of_gt (hUpos x hx)))
    calc
      _ ≤ ∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x ^ pExp + 1 :=
        intervalIntegral.integral_mono_on (by norm_num) hrInt
          (hpInt.add intervalIntegrable_const) (fun x hx =>
            IntervalDomainLpMonotonicity.rpow_le_one_add_rpow_of_nonneg_of_le
              (hUpos x hx).le hr0 hrp)
      _ = _ := by
        rw [intervalIntegral.integral_add hpInt intervalIntegrable_const,
          intervalIntegral.integral_const]
        norm_num [smul_eq_mul]
  dsimp [Cmix, Cnext, A] at hyoung ⊢
  calc
    C * descentVGradient r (2 * p.β) u v t ≤
        C * ((r / p.β) * descentMixed r p.β u v t +
          (p.μ * Theta_beta (p.β - 1) / p.β) *
            (∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x ^ r)) := hmul
    _ = (C * (r / p.β)) * descentMixed r p.β u v t +
        A * (∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x ^ r) := by
      dsimp [A]
      ring
    _ ≤ (eps * (∫ x in (0 : ℝ)..1,
          intervalDomainLift (u t) x ^ (pExp - 2) *
            |deriv (intervalDomainLift (u t)) x| ^ 2) +
        (C * (r / p.β)) ^ 2 / (4 * eps) *
          descentVGradient (2 * r - pExp) (2 * p.β) u v t) +
        A * ((∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x ^ pExp) + 1) :=
      add_le_add hyoung (mul_le_mul_of_nonneg_left hlower hA)
    _ = _ := by ring
theorem signedCross_abs_le_descentMixed
    {p : CM2Params} {T t pExp : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) :
    |lpSignedCrossIntegralM p pExp u v t| ≤
      descentMixed (pExp + p.m - 1) p.β u v t := by
  unfold lpSignedCrossIntegralM descentMixed
  let U : ℝ → ℝ := intervalDomainLift (u t)
  let V : ℝ → ℝ := intervalDomainLift (v t)
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hUpos := solution_lift_pos_Icc hsol ht
  have hVnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ V x := by
    simpa [V] using lift_v_nonneg_Icc hsol ht0 htT
  calc
    |∫ x in (0 : ℝ)..1,
        U x ^ (pExp + p.m - 2) * deriv U x * deriv V x /
          (1 + V x) ^ p.β| ≤
      ∫ x in (0 : ℝ)..1,
        |U x ^ (pExp + p.m - 2) * deriv U x * deriv V x /
          (1 + V x) ^ p.β| :=
      intervalIntegral.abs_integral_le_integral_abs (by norm_num)
    _ = ∫ x in (0 : ℝ)..1,
        U x ^ (pExp + p.m - 1 - 1) * |deriv U x| * |deriv V x| *
          (1 + V x) ^ (-p.β) := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le zero_le_one] at hx
      have hB : 0 < 1 + V x := by linarith [hVnonneg x hx]
      change |U x ^ (pExp + p.m - 2) * deriv U x * deriv V x /
          (1 + V x) ^ p.β| =
        U x ^ (pExp + p.m - 1 - 1) * |deriv U x| * |deriv V x| *
          (1 + V x) ^ (-p.β)
      rw [abs_div, abs_mul, abs_mul,
        abs_of_nonneg (Real.rpow_nonneg (hUpos x hx).le _),
        abs_of_pos (Real.rpow_pos_of_pos hB _),
        Real.rpow_neg hB.le]
      simp only [div_eq_mul_inv]
      dsimp [U]
      ring_nf
    _ = _ := by rfl
theorem doublingExponent_succ (pExp r0 : ℝ) (k : ℕ) :
    doublingExponent pExp r0 (k + 1) =
      2 * doublingExponent pExp r0 k - pExp := by
  simp only [doublingExponent, pow_succ]
  ring
theorem iteratedDescentCoeff_nonneg
    {p : CM2Params} {pExp r0 eps C0 : ℝ}
    (heps : 0 < eps) (hC0 : 0 ≤ C0) :
    ∀ k, 0 ≤ iteratedDescentCoeff p pExp r0 eps C0 k := by
  intro k
  induction k with
  | zero => exact hC0
  | succ k ih =>
      simp only [iteratedDescentCoeff]
      unfold descentNextCoeff
      positivity
theorem accumulatedDescentLower_nonneg
    {p : CM2Params} {pExp r0 eps C0 : ℝ}
    (hbeta : 1 ≤ p.β) (heps : 0 < eps) (hC0 : 0 ≤ C0) :
    ∀ k, 0 ≤ accumulatedDescentLower p pExp r0 eps C0 k := by
  intro k
  induction k with
  | zero => simp [accumulatedDescentLower]
  | succ k ih =>
      simp only [accumulatedDescentLower]
      apply add_nonneg ih
      unfold descentLowerCoeff
      have hcoeff := iteratedDescentCoeff_nonneg
        (p := p) (pExp := pExp) (r0 := r0) heps hC0 k
      have htheta := Theta_beta_nonneg (show 0 ≤ p.β - 1 by linarith)
      exact mul_nonneg hcoeff
        (div_nonneg (mul_nonneg p.hμ.le htheta) (by linarith))
/-- Iterate the exponent-doubling descent a prescribed finite number of
steps.  The exponent hypotheses are exactly what the terminal specialization
will discharge from `pExp = 2^n(1-m)`. -/
theorem finite_descent_iterate
    {p : CM2Params} {T t pExp r0 eps C0 : ℝ} {steps : ℕ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T)
    (hbeta : 1 ≤ p.β) (heps : 0 < eps) (hC0 : 0 ≤ C0)
    (hexp : ∀ k < steps,
      0 < doublingExponent pExp r0 k ∧
        doublingExponent pExp r0 k ≤ pExp) :
    C0 * descentVGradient r0 (2 * p.β) u v t ≤
      (steps : ℝ) * eps * (∫ x in (0 : ℝ)..1,
        intervalDomainLift (u t) x ^ (pExp - 2) *
          |deriv (intervalDomainLift (u t)) x| ^ 2) +
      iteratedDescentCoeff p pExp r0 eps C0 steps *
        descentVGradient (doublingExponent pExp r0 steps)
          (2 * p.β) u v t +
      accumulatedDescentLower p pExp r0 eps C0 steps *
        ((∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x ^ pExp) + 1) := by
  induction steps with
  | zero =>
      simp [doublingExponent, iteratedDescentCoeff, accumulatedDescentLower]
  | succ k ih =>
      have hexp0 : ∀ j < k,
          0 < doublingExponent pExp r0 j ∧
            doublingExponent pExp r0 j ≤ pExp :=
        fun j hj => hexp j (Nat.lt_succ_of_lt hj)
      have hih := ih hexp0
      have hk := hexp k (Nat.lt_succ_self k)
      have hcoeff := iteratedDescentCoeff_nonneg
        (p := p) (pExp := pExp) (r0 := r0) heps hC0 k
      have hstep := finite_descent_step
        (pExp := pExp) (r := doublingExponent pExp r0 k)
        (C := iteratedDescentCoeff p pExp r0 eps C0 k) (eps := eps)
        hsol ht0 htT hbeta hk.1 hk.2 hcoeff heps
      have hacc := accumulatedDescentLower_nonneg
        (p := p) (pExp := pExp) (r0 := r0) hbeta heps hC0 k
      simp only [Nat.cast_add, Nat.cast_one, iteratedDescentCoeff,
        accumulatedDescentLower, doublingExponent_succ]
      calc
        C0 * descentVGradient r0 (2 * p.β) u v t ≤
            (k : ℝ) * eps * (∫ x in (0 : ℝ)..1,
              intervalDomainLift (u t) x ^ (pExp - 2) *
                |deriv (intervalDomainLift (u t)) x| ^ 2) +
            iteratedDescentCoeff p pExp r0 eps C0 k *
              descentVGradient (doublingExponent pExp r0 k)
                (2 * p.β) u v t +
            accumulatedDescentLower p pExp r0 eps C0 k *
              ((∫ x in (0 : ℝ)..1,
                intervalDomainLift (u t) x ^ pExp) + 1) := hih
        _ ≤ (k : ℝ) * eps * (∫ x in (0 : ℝ)..1,
              intervalDomainLift (u t) x ^ (pExp - 2) *
                |deriv (intervalDomainLift (u t)) x| ^ 2) +
            (eps * (∫ x in (0 : ℝ)..1,
              intervalDomainLift (u t) x ^ (pExp - 2) *
                |deriv (intervalDomainLift (u t)) x| ^ 2) +
              descentNextCoeff p (doublingExponent pExp r0 k)
                  (iteratedDescentCoeff p pExp r0 eps C0 k) eps *
                descentVGradient
                  (2 * doublingExponent pExp r0 k - pExp)
                  (2 * p.β) u v t +
              descentLowerCoeff p
                  (iteratedDescentCoeff p pExp r0 eps C0 k) *
                ((∫ x in (0 : ℝ)..1,
                  intervalDomainLift (u t) x ^ pExp) + 1)) +
            accumulatedDescentLower p pExp r0 eps C0 k *
              ((∫ x in (0 : ℝ)..1,
                intervalDomainLift (u t) x ^ pExp) + 1) := by
          linarith
        _ = (↑k + 1) * eps * (∫ x in (0 : ℝ)..1,
              intervalDomainLift (u t) x ^ (pExp - 2) *
                |deriv (intervalDomainLift (u t)) x| ^ 2) +
            descentNextCoeff p (doublingExponent pExp r0 k)
                (iteratedDescentCoeff p pExp r0 eps C0 k) eps *
              descentVGradient
                (2 * doublingExponent pExp r0 k - pExp)
                (2 * p.β) u v t +
            (accumulatedDescentLower p pExp r0 eps C0 k +
              descentLowerCoeff p
                (iteratedDescentCoeff p pExp r0 eps C0 k)) *
              ((∫ x in (0 : ℝ)..1,
                intervalDomainLift (u t) x ^ pExp) + 1) := by ring
theorem doublingExponent_firstLevel
    (pExp m : ℝ) (k : ℕ) :
    doublingExponent pExp (pExp + 2 * (m - 1)) k =
      pExp + (2 : ℝ) ^ (k + 1) * (m - 1) := by
  unfold doublingExponent
  rw [pow_succ]
  ring
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2.IntervalDomainEnergyStep
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
/-- The terminal resolver-gradient term in the finite descent is bounded by
the elliptic reaction coefficient. -/
theorem descentVGradient_zero_le_mu
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht0 : 0 < t) (htT : t < T) (hbeta : 1 ≤ p.β) :
    descentVGradient 0 (2 * p.β) u v t ≤ p.μ := by
  let V : ℝ → ℝ := intervalDomainLift (v t)
  have hVnonneg : ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 ≤ V x := by
    intro x hx
    simpa [V, intervalDomainLift, hx] using
      hsol.v_nonneg (x := (⟨x, hx⟩ : intervalDomain.Point)) ht0 htT
  have hlog : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      |deriv V x| ≤ Real.sqrt p.μ * V x := by
    simpa [V] using elliptic_log_gradient_bound hsol ht0 htT
  have hint : IntervalIntegrable (fun x =>
      intervalDomainLift (u t) x ^ (0 : ℝ) * |deriv V x| ^ 2 *
        (1 + V x) ^ (-(2 * p.β))) volume 0 1 := by
    simpa [V] using
      descentVGradient_intervalIntegrable
        (r := (0 : ℝ)) (eta := 2 * p.β) hsol ht0 htT
  have hpoint : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      intervalDomainLift (u t) x ^ (0 : ℝ) * |deriv V x| ^ 2 *
          (1 + V x) ^ (-(2 * p.β)) ≤ p.μ := by
    intro x hx
    have hB : 1 ≤ 1 + V x := by linarith [hVnonneg x hx]
    have hBpos : 0 < 1 + V x := lt_of_lt_of_le zero_lt_one hB
    have hsqrt : (Real.sqrt p.μ) ^ 2 = p.μ := Real.sq_sqrt p.hμ.le
    have hsq : |deriv V x| ^ 2 ≤ p.μ * V x ^ 2 := by
      have hnonneg : 0 ≤ |deriv V x| := abs_nonneg _
      have hright : 0 ≤ Real.sqrt p.μ * V x :=
        mul_nonneg (Real.sqrt_nonneg _) (hVnonneg x hx)
      have hraw : |deriv V x| ^ 2 ≤ (Real.sqrt p.μ * V x) ^ 2 := by
        simpa [pow_two] using mul_self_le_mul_self hnonneg (hlog x hx)
      calc
        |deriv V x| ^ 2 ≤ (Real.sqrt p.μ * V x) ^ 2 := hraw
        _ = p.μ * V x ^ 2 := by rw [mul_pow, hsqrt]
    have hVleB : V x ≤ 1 + V x := by linarith
    have hVsq : V x ^ 2 ≤ (1 + V x) ^ (2 : ℝ) := by
      simpa only [Real.rpow_two, pow_two] using
        mul_self_le_mul_self (hVnonneg x hx) hVleB
    have hpow : (1 + V x) ^ (2 : ℝ) ≤
        (1 + V x) ^ (2 * p.β) := by
      exact Real.rpow_le_rpow_of_exponent_le hB (by nlinarith)
    have hratio : V x ^ 2 * (1 + V x) ^ (-(2 * p.β)) ≤ 1 := by
      rw [Real.rpow_neg hBpos.le]
      rw [← div_eq_mul_inv]
      exact (div_le_one (Real.rpow_pos_of_pos hBpos _)).2 (hVsq.trans hpow)
    have hweight : 0 ≤ (1 + V x) ^ (-(2 * p.β)) :=
      Real.rpow_nonneg hBpos.le _
    have hmul := mul_le_mul_of_nonneg_right hsq hweight
    have hμ : 0 ≤ p.μ := p.hμ.le
    calc
      intervalDomainLift (u t) x ^ (0 : ℝ) * |deriv V x| ^ 2 *
          (1 + V x) ^ (-(2 * p.β))
          = |deriv V x| ^ 2 * (1 + V x) ^ (-(2 * p.β)) := by
              rw [Real.rpow_zero, one_mul]
      _ ≤ (p.μ * V x ^ 2) * (1 + V x) ^ (-(2 * p.β)) := hmul
      _ = p.μ * (V x ^ 2 * (1 + V x) ^ (-(2 * p.β))) := by ring
      _ ≤ p.μ * 1 := mul_le_mul_of_nonneg_left hratio hμ
      _ = p.μ := mul_one _
  unfold descentVGradient
  change (∫ x in (0 : ℝ)..1,
      intervalDomainLift (u t) x ^ (0 : ℝ) * |deriv V x| ^ 2 *
        (1 + V x) ^ (-(2 * p.β))) ≤ p.μ
  calc
    _ ≤ ∫ _x in (0 : ℝ)..1, p.μ :=
      intervalIntegral.integral_mono_on (by norm_num) hint
        intervalIntegrable_const hpoint
    _ = p.μ := by
      rw [intervalIntegral.integral_const]
      norm_num [smul_eq_mul]
end Chemotaxis.Paper2.IntervalDomainM
end
end

open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.Paper2.IntervalDomainEnergyStep
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainM

theorem solution
    {p : CM2Params} {T pExp : ℝ} {steps : ℕ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hbeta : 1 ≤ p.β) (hm1 : p.m < 1)
    (hpdef : pExp = (2 : ℝ) ^ (steps + 1) * (1 - p.m))
    (hp : 1 < pExp) :
    0 ≤ slowDescentClosedCoeff p pExp steps ∧
      ∀ t, 0 < t → t < T →
        p.χ₀ * (pExp - 1) * lpSignedCrossIntegralM p pExp u v t ≤
          ((steps : ℝ) + 1) * ((pExp - 1) / ((steps : ℝ) + 2)) *
            (∫ x in (0 : ℝ)..1,
              intervalDomainLift (u t) x ^ (pExp - 2) *
                |deriv (intervalDomainLift (u t)) x| ^ 2) +
          slowDescentClosedCoeff p pExp steps *
            ((∫ x in (0 : ℝ)..1,
              intervalDomainLift (u t) x ^ pExp) + 1) := by
  let eps := slowDescentEps pExp steps
  let Cmix := slowDescentInitialCoeff p pExp
  let r0 := pExp + p.m - 1
  let r1 := slowDescentFirstExponent p pExp
  let C0 := slowDescentYoungCoeff p pExp steps
  let Cterminal := slowDescentTerminalCoeff p pExp steps
  let A := slowDescentAccumulatedCoeff p pExp steps
  have heps : 0 < eps := by
    dsimp [eps, slowDescentEps]
    exact div_pos (by linarith) (by positivity)
  have hCmix : 0 ≤ Cmix := by
    dsimp [Cmix, slowDescentInitialCoeff]
    exact mul_nonneg (abs_nonneg _) (by linarith)
  have hC0 : 0 ≤ C0 := by
    dsimp [C0, slowDescentYoungCoeff]
    positivity
  have hCt : 0 ≤ Cterminal := by
    dsimp [Cterminal, slowDescentTerminalCoeff]
    exact iteratedDescentCoeff_nonneg
      (p := p) (pExp := pExp)
      (r0 := slowDescentFirstExponent p pExp) heps hC0 steps
  have hA : 0 ≤ A := by
    dsimp [A, slowDescentAccumulatedCoeff]
    exact accumulatedDescentLower_nonneg
      (p := p) (pExp := pExp)
      (r0 := slowDescentFirstExponent p pExp) hbeta heps hC0 steps
  have hclosed : 0 ≤ slowDescentClosedCoeff p pExp steps := by
    unfold slowDescentClosedCoeff
    exact add_nonneg hA (mul_nonneg hCt p.hμ.le)
  refine ⟨hclosed, ?_⟩
  intro t ht0 htT
  have hsigned := signedCross_abs_le_descentMixed
    (p := p) (T := T) (t := t) (pExp := pExp) (u := u) (v := v)
    hsol ht0 htT
  have hinitialScalar :
      p.χ₀ * (pExp - 1) * lpSignedCrossIntegralM p pExp u v t ≤
        Cmix * descentMixed r0 p.β u v t := by
    have habs : |p.χ₀ * (pExp - 1) *
        lpSignedCrossIntegralM p pExp u v t| ≤
        Cmix * descentMixed r0 p.β u v t := by
      rw [abs_mul, abs_mul, abs_of_pos (by linarith : 0 < pExp - 1)]
      dsimp [Cmix, slowDescentInitialCoeff, r0]
      exact mul_le_mul_of_nonneg_left hsigned
        (mul_nonneg (abs_nonneg _) (by linarith))
    exact (le_abs_self _).trans habs
  have hinitialYoung := descentMixed_young
    (pExp := pExp) (r := r0) (C := Cmix) (eps := eps)
    hsol ht0 htT heps
  have hrnext : 2 * r0 - pExp = r1 := by
    dsimp [r0, r1, slowDescentFirstExponent]
    ring
  rw [hrnext] at hinitialYoung
  have hexp : ∀ k < steps,
      0 < doublingExponent pExp r1 k ∧
        doublingExponent pExp r1 k ≤ pExp := by
    intro k hk
    have hk' : k + 1 < steps + 1 := Nat.add_lt_add_right hk 1
    have hpowlt : (2 : ℝ) ^ (k + 1) < (2 : ℝ) ^ (steps + 1) :=
      pow_lt_pow_right₀ (by norm_num) hk'
    have hd : 0 < 1 - p.m := by linarith
    have hformula : doublingExponent pExp r1 k =
        pExp + (2 : ℝ) ^ (k + 1) * (p.m - 1) := by
      dsimp [r1, slowDescentFirstExponent]
      exact doublingExponent_firstLevel pExp p.m k
    rw [hformula, hpdef]
    constructor
    · have hmul := mul_lt_mul_of_pos_right hpowlt hd
      nlinarith
    · have hpowpos : 0 ≤ (2 : ℝ) ^ (k + 1) := by positivity
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hpowpos
        (by linarith : p.m - 1 ≤ 0)]
  have hiter := finite_descent_iterate
    (p := p) (T := T) (t := t) (pExp := pExp) (r0 := r1)
    (eps := eps) (C0 := C0) (steps := steps) (u := u) (v := v)
    hsol ht0 htT hbeta heps hC0 hexp
  have hterminal : doublingExponent pExp r1 steps = 0 := by
    have hformula : doublingExponent pExp r1 steps =
        pExp + (2 : ℝ) ^ (steps + 1) * (p.m - 1) := by
      dsimp [r1, slowDescentFirstExponent]
      exact doublingExponent_firstLevel pExp p.m steps
    rw [hformula, hpdef]
    ring
  rw [hterminal] at hiter
  have hterm := mul_le_mul_of_nonneg_left
    (descentVGradient_zero_le_mu hsol ht0 htT hbeta) hCt
  let Y : ℝ := ∫ x in (0 : ℝ)..1, intervalDomainLift (u t) x ^ pExp
  have ht : t ∈ Set.Ioo (0 : ℝ) T := ⟨ht0, htT⟩
  have hY : 0 ≤ Y := by
    dsimp [Y]
    exact intervalIntegral.integral_nonneg (by norm_num) (fun x hx =>
      Real.rpow_nonneg (solution_lift_pos_Icc hsol ht x hx).le _)
  have hterm' : Cterminal * descentVGradient 0 (2 * p.β) u v t ≤
      Cterminal * p.μ * (Y + 1) := by
    calc
      Cterminal * descentVGradient 0 (2 * p.β) u v t
          ≤ Cterminal * p.μ := hterm
      _ ≤ Cterminal * p.μ * (Y + 1) := by
        have hcmu : 0 ≤ Cterminal * p.μ := mul_nonneg hCt p.hμ.le
        nlinarith
  have hfirst :
      p.χ₀ * (pExp - 1) * lpSignedCrossIntegralM p pExp u v t ≤
        eps * (∫ x in (0 : ℝ)..1,
          intervalDomainLift (u t) x ^ (pExp - 2) *
            |deriv (intervalDomainLift (u t)) x| ^ 2) +
        C0 * descentVGradient r1 (2 * p.β) u v t := by
    calc
      _ ≤ Cmix * descentMixed r0 p.β u v t := hinitialScalar
      _ ≤ _ := by simpa [C0, slowDescentYoungCoeff] using hinitialYoung
  have hiter' :
      C0 * descentVGradient r1 (2 * p.β) u v t ≤
        (steps : ℝ) * eps * (∫ x in (0 : ℝ)..1,
          intervalDomainLift (u t) x ^ (pExp - 2) *
            |deriv (intervalDomainLift (u t)) x| ^ 2) +
        Cterminal * descentVGradient 0 (2 * p.β) u v t +
        A * (Y + 1) := by
    simpa [Cterminal, A, Y, slowDescentTerminalCoeff,
      slowDescentAccumulatedCoeff] using hiter
  have hcombined :
      p.χ₀ * (pExp - 1) * lpSignedCrossIntegralM p pExp u v t ≤
        ((steps : ℝ) + 1) * eps * (∫ x in (0 : ℝ)..1,
          intervalDomainLift (u t) x ^ (pExp - 2) *
            |deriv (intervalDomainLift (u t)) x| ^ 2) +
        Cterminal * descentVGradient 0 (2 * p.β) u v t +
        A * (Y + 1) := by
    linarith
  have hclosedTerm :
      Cterminal * descentVGradient 0 (2 * p.β) u v t + A * (Y + 1) ≤
        (A + Cterminal * p.μ) * (Y + 1) := by
    nlinarith [hterm']
  calc
    p.χ₀ * (pExp - 1) * lpSignedCrossIntegralM p pExp u v t ≤
        ((steps : ℝ) + 1) * eps * (∫ x in (0 : ℝ)..1,
          intervalDomainLift (u t) x ^ (pExp - 2) *
            |deriv (intervalDomainLift (u t)) x| ^ 2) +
        Cterminal * descentVGradient 0 (2 * p.β) u v t +
        A * (Y + 1) := hcombined
    _ ≤ ((steps : ℝ) + 1) * eps * (∫ x in (0 : ℝ)..1,
          intervalDomainLift (u t) x ^ (pExp - 2) *
            |deriv (intervalDomainLift (u t)) x| ^ 2) +
        (A + Cterminal * p.μ) * (Y + 1) :=
      by linarith
    _ = ((steps : ℝ) + 1) * ((pExp - 1) / ((steps : ℝ) + 2)) *
          (∫ x in (0 : ℝ)..1,
            intervalDomainLift (u t) x ^ (pExp - 2) *
              |deriv (intervalDomainLift (u t)) x| ^ 2) +
        slowDescentClosedCoeff p pExp steps *
          ((∫ x in (0 : ℝ)..1,
            intervalDomainLift (u t) x ^ pExp) + 1) := by
      dsimp [eps, slowDescentEps, A, Cterminal, Y,
        slowDescentClosedCoeff]
