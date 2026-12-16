-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainM_solution_signal_bounds_of_population_box
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:32:08.822861+00:00
-- url     : https://prove2.me/submissions/0b19f8e5-ac83-4b38-b071-95b02f72065c

import Definitions.hex_00.hex_80.Def_Chemotaxis_Paper2_IntervalDomainC2Extraction
import Definitions.hex_17.hex_11.Def_Chemotaxis_Paper2_IntervalDomainLogisticWeakH2Conversion
import Definitions.hex_14.hex_62.Def_Chemotaxis_Paper3_IntervalDomainConstantResolver
import Definitions.hex_39.hex_b9.Def_Chemotaxis_Paper3_IntervalDomainResolverOscillation
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.Field.GeomSum
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Nat
import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Order.Filter.Basic
import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Theorems.hex_f1.hex_82.Thm_Chemotaxis_MinPersistenceAtoms_elliptic_sup_bound
import Theorems.hex_3e.hex_17.Thm_Chemotaxis_Paper2_IntervalDomainM_solution_v_rawCoeff_ellipticM

set_option maxSynthPendingDepth 3

section
open MeasureTheory Set
open scoped Topology
namespace Chemotaxis.IntervalFullKernelRegularity
open Chemotaxis.IntervalDomain
attribute [-instance] Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- **Closed-boundary upgrade of an interior agreement (density bridge).**  Two
functions that agree on the open interior `(0,1)` and are *continuous on the
closed* `[0,1]` agree on all of `[0,1]`, including the endpoints.  The interior
`(0,1)` is dense in `[0,1]` (its closure is `[0,1]`), so the agreement extends to
the closure by `Set.EqOn.of_subset_closure`.  This converts the open-interior
heat-value representation (`DuhamelHeatValueRepresentation`, stated on `Ioo`) into
the closed-`Icc` agreement that the Neumann IBP / energy machinery consumes,
*provided* closed-`[0,1]` continuity is available (which conjunct (7)'s
`ContDiffOn ℝ 2 _ (Icc 0 1)` supplies). -/
theorem eqOn_Icc_of_eqOn_Ioo_of_continuousOn
    {f S : ℝ → ℝ}
    (hf : ContinuousOn f (Set.Icc (0 : ℝ) 1))
    (hS : ContinuousOn S (Set.Icc (0 : ℝ) 1))
    (h : Set.EqOn f S (Set.Ioo (0 : ℝ) 1)) :
    Set.EqOn f S (Set.Icc (0 : ℝ) 1) := by
  refine Set.EqOn.of_subset_closure h hf hS Set.Ioo_subset_Icc_self ?_
  rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
end Chemotaxis.IntervalFullKernelRegularity
end

section
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalEllipticCharacterization
open Chemotaxis.PDE
open Chemotaxis.Paper3
open Chemotaxis.IntervalCosineInversion
open Chemotaxis.IntervalResolverWeakBounds
open Chemotaxis.IntervalResolverGradientTransfer
open Chemotaxis.IntervalNeumannFullKernel (cosineCoeffs)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The resolver coefficient equals the cosine coefficient of the actual
chemical slice for the faithful domain. -/
theorem solution_v_resolverCoeff_eqM
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T) (k : ℕ) :
    (intervalNeumannResolverCoeff p (u t) k).re =
      cosineCoeffs (intervalDomainLift (v t)) k := by
  classical
  set Iv : ℝ := ∫ x in (0 : ℝ)..1,
    Real.cos ((k : ℝ) * Real.pi * x) * intervalDomainLift (v t) x with hIv
  set Is : ℝ := ∫ x in (0 : ℝ)..1,
    Real.cos ((k : ℝ) * Real.pi * x) *
      (p.ν * intervalDomainLift (u t) x ^ p.γ) with hIs
  set fac : ℝ := if k = 0 then (1 : ℝ) else 2 with hfac
  have hden_pos : 0 < p.μ + ((k : ℝ) * Real.pi) ^ 2 :=
    add_pos_of_pos_of_nonneg p.hμ (sq_nonneg _)
  have hB : (p.μ + ((k : ℝ) * Real.pi) ^ 2) * Iv = Is :=
    solution_v_rawCoeff_ellipticM hsol ht k
  have hres := intervalNeumannResolverCoeff_elliptic p (u t) k
  have hresRe :
      (p.μ + unitIntervalNeumannSpectrum.eigenvalue k) *
          (intervalNeumannResolverCoeff p (u t) k).re =
        (intervalNeumannResolverSourceCoeff p (u t) k).re := by
    have hcast :
        ((p.μ : ℂ) + (unitIntervalNeumannSpectrum.eigenvalue k : ℂ)) =
          (((p.μ + unitIntervalNeumannSpectrum.eigenvalue k : ℝ)) : ℂ) := by
      push_cast
      ring
    have hk := congrArg Complex.re hres
    rw [hcast, Complex.re_ofReal_mul] at hk
    exact hk
  have hlam : unitIntervalNeumannSpectrum.eigenvalue k =
      ((k : ℝ) * Real.pi) ^ 2 := by
    change (k : ℝ) ^ 2 * Real.pi ^ 2 = _
    ring
  rw [hlam] at hresRe
  rw [sourceCoeff_re_eq] at hresRe
  rw [cosineCoeffs_lift_eq]
  have hIvfac : (p.μ + ((k : ℝ) * Real.pi) ^ 2) * (fac * Iv) = fac * Is := by
    rw [show (p.μ + ((k : ℝ) * Real.pi) ^ 2) * (fac * Iv) =
      fac * ((p.μ + ((k : ℝ) * Real.pi) ^ 2) * Iv) by ring, hB]
  have hcancel : (p.μ + ((k : ℝ) * Real.pi) ^ 2) *
      (intervalNeumannResolverCoeff p (u t) k).re =
      (p.μ + ((k : ℝ) * Real.pi) ^ 2) * (fac * Iv) := by
    rw [hIvfac]
    rw [← hfac, ← hIs] at hresRe
    exact hresRe
  exact mul_left_cancel₀ (ne_of_gt hden_pos) hcancel
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise resolver identification on the open spatial interval. -/
theorem solution_v_eq_resolver_pointwiseM
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    intervalNeumannResolverR p (u t) ⟨x, Ioo_subset_Icc_self hx⟩ =
      intervalDomainLift (v t) x := by
  classical
  have hreg : intervalDomainClassicalRegularity T u v := hsol.regularity
  obtain ⟨hC2v, hbc0, hbc1⟩ := (hreg.2.2.2.2.1 t ht).2
  obtain ⟨htend0, htend1⟩ := (hreg.2.2.2.1 t ht).2
  let F : ℝ → ℝ := liftRepr (v t)
  have hVcontOn : ContinuousOn (intervalDomainLift (v t)) (Icc (0 : ℝ) 1) :=
    hC2v.continuousOn
  have hFcont : Continuous F := liftRepr_continuous hVcontOn
  have hFeqOn : ∀ y ∈ Icc (0 : ℝ) 1,
      F y = intervalDomainLift (v t) y := fun y hy => liftRepr_eq_on_Icc hy
  have hFcoeff : ∀ k,
      cosineCoeffs F k = cosineCoeffs (intervalDomainLift (v t)) k :=
    fun k => cosineCoeffs_liftRepr k
  have hFsum : Summable (fun n : ℤ => fourierCoeff (reflCircle F) n) :=
    fourierCoeff_reflCircle_summable_of_repr
      hFcont hC2v hFeqOn htend0 htend1 hbc0 hbc1
  have hUcont : ContinuousOn (intervalDomainLift (u t)) (Icc (0 : ℝ) 1) :=
    (hreg.2.2.2.2.1 t ht).1.1.continuousOn
  have hsrcL2 : Summable fun k : ℕ =>
      ((intervalNeumannResolverSourceCoeff p (u t) k).re) ^ 2 := by
    simpa [intervalNeumannResolverSourceCoeff_zero, sub_zero] using
      resolverSourceCoeff_re_sq_summable_of_continuousOn p hUcont
  have hRsum := resolver_cosineSeries_summable_of_sourceL2 p hsrcL2 x
  have hinv : HasSum
      (fun k => unitIntervalCosineMode k x * cosineCoeffs F k) (F x) :=
    intervalCosine_hasSum_pointwise F hFcont hx hFsum
  have hterm : ∀ k : ℕ,
      unitIntervalCosineMode k x * cosineCoeffs F k =
        (intervalNeumannResolverCoeff p (u t) k).re *
          unitIntervalCosineMode k x := by
    intro k
    rw [hFcoeff k, ← solution_v_resolverCoeff_eqM hsol ht k]
    ring
  have hinv' : HasSum
      (fun k => (intervalNeumannResolverCoeff p (u t) k).re *
        unitIntervalCosineMode k x) (F x) := by
    refine hinv.congr_fun ?_
    intro k
    exact (hterm k).symm
  rw [show intervalNeumannResolverR p (u t) ⟨x, Ioo_subset_Icc_self hx⟩ =
      ∑' k : ℕ, (intervalNeumannResolverCoeff p (u t) k).re *
        unitIntervalCosineMode k x by simp only [intervalNeumannResolverR],
    hinv'.tsum_eq, hFeqOn x (Ioo_subset_Icc_self hx)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The chemical derivative agrees with the resolver gradient on the closed
unit interval; endpoint equality is the common Neumann value zero. -/
theorem solution_lift_v_deriv_eq_resolverGrad_IccM
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    deriv (intervalDomainLift (v t)) x = resolverGradReal p (u t) x := by
  rcases eq_or_lt_of_le hx.1 with rfl | hx0
  · rw [(hsol.regularity.2.2.2.2.1 t ht).2.2.1]
    exact (Chemotaxis.Paper2.resolverGradReal_zero p (u t)).symm
  · rcases eq_or_lt_of_le hx.2 with rfl | hx1
    · rw [(hsol.regularity.2.2.2.2.1 t ht).2.2.2]
      exact (Chemotaxis.Paper2.resolverGradReal_one p (u t)).symm
    · have hxIoo : x ∈ Ioo (0 : ℝ) 1 := ⟨hx0, hx1⟩
      have hUcont : ContinuousOn (intervalDomainLift (u t)) (Icc (0 : ℝ) 1) :=
        (hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn
      have hRderiv :=
        intervalNeumannResolverR_lift_hasDerivAt_resolverGradReal_of_continuousOn
          p hUcont hxIoo
      have hEq : intervalDomainLift (v t) =ᶠ[nhds x]
          fun z => intervalDomainLift (intervalNeumannResolverR p (u t)) z := by
        refine eventuallyEq_of_mem (isOpen_Ioo.mem_nhds hxIoo) ?_
        intro z hz
        have hzIcc := Ioo_subset_Icc_self hz
        simpa [intervalDomainLift, hzIcc] using
          (solution_v_eq_resolver_pointwiseM hsol ht hz).symm
      rw [hEq.deriv_eq, hRderiv.deriv]
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
open Set Topology
open scoped Topology
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.IntervalResolverWeakBounds
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- The faithful chemical slice agrees with its Neumann resolver on the closed
unit interval. -/
theorem solution_v_eq_resolver_pointwise_IccM
    {p : CM2Params} {T : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {t x : ℝ} (ht : t ∈ Ioo (0 : ℝ) T)
    (hx : x ∈ Icc (0 : ℝ) 1) :
    intervalNeumannResolverR p (u t) ⟨x, hx⟩ =
      intervalDomainLift (v t) x := by
  classical
  let R : ℝ → ℝ := fun z =>
    ∑' k : ℕ, (intervalNeumannResolverCoeff p (u t) k).re *
      unitIntervalCosineMode k z
  have hUcont : ContinuousOn (intervalDomainLift (u t)) (Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).1.1.continuousOn
  have hRcont : Continuous R := by
    have hsrcL2 : Summable fun k : ℕ =>
        ((intervalNeumannResolverSourceCoeff p (u t) k).re) ^ 2 := by
      simpa [Chemotaxis.Paper2.intervalNeumannResolverSourceCoeff_zero] using
        resolverSourceCoeff_re_sq_summable_of_continuousOn p hUcont
    have hseries0 := resolver_cosineSeries_summable_of_sourceL2 p hsrcL2 0
    have habs : Summable fun k : ℕ =>
        |(intervalNeumannResolverCoeff p (u t) k).re| := by
      simpa [unitIntervalCosineMode, Real.norm_eq_abs] using hseries0.norm
    refine continuous_tsum (fun k => ?_) habs (fun k z => ?_)
    · exact continuous_const.mul
        (Real.continuous_cos.comp (by fun_prop))
    · rw [Real.norm_eq_abs, abs_mul]
      have hcos : |unitIntervalCosineMode k z| ≤ 1 :=
        Real.abs_cos_le_one _
      exact (mul_le_mul_of_nonneg_left hcos (abs_nonneg _)).trans_eq
        (mul_one _)
  have hVcont : ContinuousOn (intervalDomainLift (v t)) (Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 t ht).2.1.continuousOn
  have hIoo : EqOn R (intervalDomainLift (v t)) (Ioo (0 : ℝ) 1) := by
    intro y hy
    have hagree := solution_v_eq_resolver_pointwiseM hsol ht hy
    simpa [R, intervalNeumannResolverR] using hagree
  have hIcc : EqOn R (intervalDomainLift (v t)) (Icc (0 : ℝ) 1) :=
    Chemotaxis.IntervalFullKernelRegularity.eqOn_Icc_of_eqOn_Ioo_of_continuousOn
      hRcont.continuousOn hVcont hIoo
  simpa [R, intervalNeumannResolverR] using hIcc hx
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open MeasureTheory intervalIntegral
open Chemotaxis.IntervalDomain Chemotaxis.PDE
open Chemotaxis.PDE.ResolventEstimate
open Chemotaxis.IntervalResolverWeakBounds
open Chemotaxis.Paper2
open scoped BigOperators
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
 theorem constant_lift_continuousOn (c : ℝ) :
    ContinuousOn (intervalDomainLift (fun _ : intervalDomainPoint => c))
      (Set.Icc (0 : ℝ) 1) := by
  have hc : ContinuousOn (fun _ : ℝ => c) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const
  refine hc.congr ?_
  intro x hx
  simp [intervalDomainLift, hx]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Direct cosine--Bessel estimate after subtracting a constant lower
envelope.  Unlike the local Lipschitz estimate, this retains the exact power
oscillation `uMax^gamma-uMin^gamma` and therefore the paper's threshold.
-/
theorem source_coeffL2Norm_le_power_oscillation
    (p : CM2Params) {u : intervalDomainPoint → ℝ} {uMin uMax : ℝ}
    (huMin : 0 ≤ uMin)
    (hUcont : ContinuousOn (intervalDomainLift u) (Set.Icc (0 : ℝ) 1))
    (hlo : ∀ x ∈ Set.Icc (0 : ℝ) 1, uMin ≤ intervalDomainLift u x)
    (hhi : ∀ x ∈ Set.Icc (0 : ℝ) 1, intervalDomainLift u x ≤ uMax) :
    coeffL2Norm
        (fun k : ℕ => intervalNeumannResolverSourceCoeff p u k -
          intervalNeumannResolverSourceCoeff p (fun _ => uMin) k)
      ≤ 2 * (p.ν * (uMax ^ p.γ - uMin ^ p.γ)) := by
  let u0 : intervalDomainPoint → ℝ := fun _ => uMin
  have hU0cont : ContinuousOn (intervalDomainLift u0) (Set.Icc (0 : ℝ) 1) :=
    constant_lift_continuousOn uMin
  have hsrcCont : ContinuousOn
      (fun x : ℝ => p.ν * intervalDomainLift u x ^ p.γ)
      (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.mul
      (hUcont.rpow_const (fun _ _ => Or.inr p.hγ.le))
  have hsrc0Cont : ContinuousOn
      (fun x : ℝ => p.ν * intervalDomainLift u0 x ^ p.γ)
      (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.mul
      (hU0cont.rpow_const (fun _ _ => Or.inr p.hγ.le))
  have h0mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  have huMax : 0 ≤ uMax := le_trans huMin <| le_trans (hlo 0 h0mem) (hhi 0 h0mem)
  have hgap : 0 ≤ uMax ^ p.γ - uMin ^ p.γ := by
    exact sub_nonneg.mpr <| Real.rpow_le_rpow huMin
      (le_trans (hlo 0 h0mem) (hhi 0 h0mem)) p.hγ.le
  let L : ℝ := p.ν * (uMax ^ p.γ - uMin ^ p.γ)
  have hL : 0 ≤ L := mul_nonneg p.hν.le hgap
  have hpoint : ∀ x ∈ Set.Icc (0 : ℝ) 1,
      (p.ν * intervalDomainLift u x ^ p.γ -
          p.ν * intervalDomainLift u0 x ^ p.γ) ^ 2 ≤ L ^ 2 := by
    intro x hx
    have hu0 : intervalDomainLift u0 x = uMin := by
      simp [u0, intervalDomainLift, hx]
    have hux0 : 0 ≤ intervalDomainLift u x := huMin.trans (hlo x hx)
    have hpLo : uMin ^ p.γ ≤ intervalDomainLift u x ^ p.γ :=
      Real.rpow_le_rpow huMin (hlo x hx) p.hγ.le
    have hpHi : intervalDomainLift u x ^ p.γ ≤ uMax ^ p.γ :=
      Real.rpow_le_rpow hux0 (hhi x hx) p.hγ.le
    have hdiff0 : 0 ≤ p.ν * intervalDomainLift u x ^ p.γ -
        p.ν * intervalDomainLift u0 x ^ p.γ := by
      rw [hu0]
      exact sub_nonneg.mpr <| mul_le_mul_of_nonneg_left hpLo p.hν.le
    have hdiffL : p.ν * intervalDomainLift u x ^ p.γ -
        p.ν * intervalDomainLift u0 x ^ p.γ ≤ L := by
      rw [hu0]
      dsimp [L]
      nlinarith [mul_le_mul_of_nonneg_left hpHi p.hν.le]
    nlinarith
  have hsqCont : ContinuousOn
      (fun x : ℝ =>
        (p.ν * intervalDomainLift u x ^ p.γ -
          p.ν * intervalDomainLift u0 x ^ p.γ) ^ 2)
      (Set.uIcc (0 : ℝ) 1) := by
    rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    exact (hsrcCont.sub hsrc0Cont).pow 2
  have hInt :
      (∫ x in (0 : ℝ)..1,
        (p.ν * intervalDomainLift u x ^ p.γ -
          p.ν * intervalDomainLift u0 x ^ p.γ) ^ 2) ≤ L ^ 2 := by
    have hconstInt : IntervalIntegrable (fun _ : ℝ => L ^ 2) volume 0 1 :=
      continuous_const.intervalIntegrable 0 1
    have hmono := intervalIntegral.integral_mono_on (by norm_num)
      hsqCont.intervalIntegrable hconstInt hpoint
    simpa using hmono
  have henergy := sourceCoeff_diff_energy_le_integral_of_continuousOn
    p hsrcCont hsrc0Cont
  rw [coeffL2Norm]
  have henergy' :
      coeffL2Energy
          (fun k : ℕ => intervalNeumannResolverSourceCoeff p u k -
            intervalNeumannResolverSourceCoeff p u0 k) ≤ (2 * L) ^ 2 := by
    calc
      coeffL2Energy
          (fun k : ℕ => intervalNeumannResolverSourceCoeff p u k -
            intervalNeumannResolverSourceCoeff p u0 k)
          ≤ 4 * ∫ x in (0 : ℝ)..1,
              (p.ν * intervalDomainLift u x ^ p.γ -
                p.ν * intervalDomainLift u0 x ^ p.γ) ^ 2 := henergy
      _ ≤ 4 * L ^ 2 := mul_le_mul_of_nonneg_left hInt (by norm_num)
      _ = (2 * L) ^ 2 := by ring
  calc
    Real.sqrt
        (coeffL2Energy
          (fun k : ℕ => intervalNeumannResolverSourceCoeff p u k -
            intervalNeumannResolverSourceCoeff p (fun _ => uMin) k))
        ≤ Real.sqrt ((2 * L) ^ 2) := by
          simpa [u0] using Real.sqrt_le_sqrt henergy'
    _ = 2 * L := by rw [Real.sqrt_sq (by positivity)]
    _ = 2 * (p.ν * (uMax ^ p.γ - uMin ^ p.γ)) := rfl
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- Concrete unit-interval version of Paper 3, Lemma 7.1. -/
theorem intervalDomain_resolverGradient_abs_le_power_oscillation
    (p : CM2Params) {u : intervalDomainPoint → ℝ} {uMin uMax x : ℝ}
    (huMin : 0 ≤ uMin)
    (hUcont : ContinuousOn (intervalDomainLift u) (Set.Icc (0 : ℝ) 1))
    (hlo : ∀ y ∈ Set.Icc (0 : ℝ) 1, uMin ≤ intervalDomainLift u y)
    (hhi : ∀ y ∈ Set.Icc (0 : ℝ) 1, intervalDomainLift u y ≤ uMax)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    |resolverGradReal p u x| ≤
      unitIntervalResolverGradientOscillationConstant p *
        (p.ν * (uMax ^ p.γ - uMin ^ p.γ)) := by
  let u0 : intervalDomainPoint → ℝ := fun _ => uMin
  have hU0cont : ContinuousOn (intervalDomainLift u0) (Set.Icc (0 : ℝ) 1) :=
    constant_lift_continuousOn uMin
  have hsrc := resolverSourceCoeff_diff_re_sq_summable_of_continuousOn
    p hUcont hU0cont
  have hl2u : Summable fun k : ℕ =>
      ((intervalNeumannResolverSourceCoeff p u k).re) ^ 2 := by
    simpa [intervalNeumannResolverSourceCoeff_zero, sub_zero] using
      resolverSourceCoeff_re_sq_summable_of_continuousOn p hUcont
  have hl2u0 : Summable fun k : ℕ =>
      ((intervalNeumannResolverSourceCoeff p u0 k).re) ^ 2 := by
    simpa [intervalNeumannResolverSourceCoeff_zero, sub_zero] using
      resolverSourceCoeff_re_sq_summable_of_continuousOn p hU0cont
  have hsumu := resolver_sineSeries_summable_of_sourceL2 p hl2u x
  have hsumu0 := resolver_sineSeries_summable_of_sourceL2 p hl2u0 x
  have hgrad := intervalNeumannResolverR_grad_sup_lipschitz
    p u u0 hsrc ⟨x, hx⟩ hsumu hsumu0
  have hu0grad : resolverGradReal p u0 x = 0 := by
    rw [resolverGradReal_eq p u0 ⟨x, hx⟩]
    exact intervalNeumannResolverRGrad_const p uMin ⟨x, hx⟩
  rw [← resolverGradReal_eq p u ⟨x, hx⟩,
    ← resolverGradReal_eq p u0 ⟨x, hx⟩, hu0grad, sub_zero] at hgrad
  refine hgrad.trans ?_
  have hcoeff := source_coeffL2Norm_le_power_oscillation
    p huMin hUcont hlo hhi
  unfold unitIntervalResolverGradientOscillationConstant
  calc
    Real.sqrt
          (∑' k : ℕ, (intervalNeumannResolverGradWeight p k) ^ 2) *
        coeffL2Norm
          (fun k : ℕ => intervalNeumannResolverSourceCoeff p u k -
            intervalNeumannResolverSourceCoeff p u0 k)
      ≤ Real.sqrt
          (∑' k : ℕ, (intervalNeumannResolverGradWeight p k) ^ 2) *
            (2 * (p.ν * (uMax ^ p.γ - uMin ^ p.γ))) :=
        mul_le_mul_of_nonneg_left (by simpa [u0] using hcoeff)
          (Real.sqrt_nonneg _)
    _ = 2 * Real.sqrt
          (∑' k : ℕ, (intervalNeumannResolverGradWeight p k) ^ 2) *
            (p.ν * (uMax ^ p.γ - uMin ^ p.γ)) := by ring
end
end Chemotaxis.Paper3
end

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Filter Set Topology
open Chemotaxis.IntervalDomain Chemotaxis.PDE
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.IntervalResolverPositivity
open Chemotaxis.IntervalDomainResolverStrictPos
open Chemotaxis.IntervalResolverWeakBounds
open Chemotaxis.MinPersistenceAtoms
open Chemotaxis.IntervalNeumannFullKernel
open Chemotaxis.IntervalDomainLogisticWeakH2Conversion
open Chemotaxis.IntervalPicardLimitCoeffConv (cosineCoeffs_sub_eq)
open Chemotaxis
open Chemotaxis.Paper3
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem solution
    (p : CM2Params) {T t uMin uMax : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) (huMin : 0 ≤ uMin)
    (hlo : ∀ y ∈ Icc (0 : ℝ) 1, uMin ≤ intervalDomainLift (u t) y)
    (hhi : ∀ y ∈ Icc (0 : ℝ) 1, intervalDomainLift (u t) y ≤ uMax) :
    ∀ x ∈ Icc (0 : ℝ) 1,
      p.ν * uMin ^ p.γ / p.μ ≤ intervalDomainLift (v t) x ∧
      intervalDomainLift (v t) x ≤ p.ν * uMax ^ p.γ / p.μ ∧
      |deriv (intervalDomainLift (v t)) x| ≤
        unitIntervalResolverGradientOscillationConstant p *
          (p.ν * (uMax ^ p.γ - uMin ^ p.γ)) := by
  obtain ⟨hC2, _, _, hNeu, hClosed, _, _⟩ := hsol.regularity
  have hUcont : ContinuousOn (intervalDomainLift (u t)) (Icc (0 : ℝ) 1) :=
    (hClosed t ht).1.1.continuousOn
  have hVcont : ContinuousOn (intervalDomainLift (v t)) (Icc (0 : ℝ) 1) :=
    (hClosed t ht).2.1.continuousOn
  have hVc2 : ContDiffOn ℝ 2 (intervalDomainLift (v t)) (Ioo (0 : ℝ) 1) :=
    (hC2 t ht).2
  have huMax : 0 ≤ uMax := by
    have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
    exact huMin.trans ((hlo 0 h0).trans (hhi 0 h0))
  -- A globally continuous clamped representative is used only to invoke the
  -- already proved positivity of the Neumann resolvent.
  let U : ℝ → ℝ := fun y => intervalDomainLift (u t) (clamp01 y)
  let f : ℝ → ℝ := fun y => p.ν * U y ^ p.γ
  let c0 : ℝ := p.ν * uMin ^ p.γ
  have hUcont_global : Continuous U := by
    refine continuousOn_univ.mp ?_
    exact hUcont.comp clamp01_continuous.continuousOn
      (fun y _ => clamp01_mem y)
  have hf_cont : Continuous f := by
    exact continuous_const.mul
      ((Real.continuous_rpow_const p.hγ.le).comp hUcont_global)
  have hf_ge : ∀ y, c0 ≤ f y := by
    intro y
    have hy := clamp01_mem y
    have hUy : 0 ≤ U y := huMin.trans (hlo (clamp01 y) hy)
    have hp := Real.rpow_le_rpow huMin (hlo (clamp01 y) hy) p.hγ.le
    exact mul_le_mul_of_nonneg_left hp p.hν.le
  have hf_coeff : ∀ k,
      cosineCoeffs f k =
        (intervalNeumannResolverSourceCoeff p (u t) k).re := by
    intro k
    calc
      cosineCoeffs f k =
          cosineCoeffs
            (fun y => p.ν * intervalDomainLift (u t) y ^ p.γ) k := by
              apply cosineCoeffs_congr_on_Icc
              intro y hy
              simp only [f, U, clamp01_eq_self hy]
      _ = (intervalNeumannResolverSourceCoeff p (u t) k).re := by
        symm
        exact resolverSourceCoeff_re_eq_cosineCoeffs p (u t) k
  have hf_sq : Summable (fun k : ℕ => (cosineCoeffs f k) ^ 2) := by
    have hbase : Summable (fun k : ℕ =>
        ((intervalNeumannResolverSourceCoeff p (u t) k).re) ^ 2) := by
      simpa [intervalNeumannResolverSourceCoeff_zero, sub_zero] using
        resolverSourceCoeff_re_sq_summable_of_continuousOn p hUcont
    exact hbase.congr (fun k => by rw [hf_coeff k])
  let u0 : intervalDomainPoint → ℝ := fun _ => uMin
  have hU0cont : ContinuousOn (intervalDomainLift u0) (Icc (0 : ℝ) 1) := by
    refine (continuousOn_const : ContinuousOn (fun _ : ℝ => uMin)
      (Icc (0 : ℝ) 1)).congr ?_
    intro y hy
    simp [u0, intervalDomainLift, hy]
  have hc0_coeff : ∀ k,
      cosineCoeffs (fun _ : ℝ => c0) k =
        (intervalNeumannResolverSourceCoeff p u0 k).re := by
    intro k
    calc
      cosineCoeffs (fun _ : ℝ => c0) k =
          cosineCoeffs
            (fun y => p.ν * intervalDomainLift u0 y ^ p.γ) k := by
              apply cosineCoeffs_congr_on_Icc
              intro y hy
              simp [c0, u0, intervalDomainLift, hy]
      _ = (intervalNeumannResolverSourceCoeff p u0 k).re := by
        symm
        exact resolverSourceCoeff_re_eq_cosineCoeffs p u0 k
  have hf_sub_coeff : ∀ k,
      cosineCoeffs (fun y => f y - c0) k =
        (intervalNeumannResolverSourceCoeff p (u t) k).re -
          (intervalNeumannResolverSourceCoeff p u0 k).re := by
    intro k
    rw [cosineCoeffs_sub_eq hf_cont.continuousOn continuousOn_const,
      hf_coeff k, hc0_coeff k]
  have hf_sub_sq : Summable
      (fun k : ℕ => (cosineCoeffs (fun y => f y - c0) k) ^ 2) := by
    have h := resolverSourceCoeff_diff_re_sq_summable_of_continuousOn
      p hUcont hU0cont
    exact h.congr (fun k => by rw [hf_sub_coeff k]; simp)
  have hRlower : ∀ xp : intervalDomainPoint,
      c0 / p.μ ≤ intervalNeumannResolverR p (u t) xp := by
    intro xp
    exact intervalNeumannResolverR_ge_of_source_ge
      hf_cont hf_ge hf_coeff hf_sq hf_sub_sq xp
  -- The upper order bound follows directly from the closed-interval elliptic
  -- maximum principle applied to the physical signal.
  let B : ℝ := p.ν * uMax ^ p.γ
  have hB : 0 ≤ B := mul_nonneg p.hν.le (Real.rpow_nonneg huMax _)
  have hVd1 : ∀ y ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (intervalDomainLift (v t)) y := by
    intro y hy
    exact (hVc2.differentiableOn (by norm_num)).differentiableAt
      (isOpen_Ioo.mem_nhds hy)
  have hVd2 : ∀ y ∈ Ioo (0 : ℝ) 1,
      DifferentiableAt ℝ (deriv (intervalDomainLift (v t))) y := by
    intro y hy
    exact ((contDiffOn_two_hasDerivAt_pair isOpen_Ioo hVc2 hy).2).differentiableAt
  have hVPDE : ∀ y ∈ Ioo (0 : ℝ) 1,
      deriv (deriv (intervalDomainLift (v t))) y =
        p.μ * intervalDomainLift (v t) y -
          p.ν * intervalDomainLift (u t) y ^ p.γ := by
    intro y hy
    let yp : intervalDomainPoint := ⟨y, Ioo_subset_Icc_self hy⟩
    have hpde := hsol.pde_v ht.1 ht.2 (x := yp) hy
    have hu : intervalDomainLift (u t) y = u t yp := by
      rw [intervalDomainLift, dif_pos (Ioo_subset_Icc_self hy)]
    have hv : intervalDomainLift (v t) y = v t yp := by
      rw [intervalDomainLift, dif_pos (Ioo_subset_Icc_self hy)]
    have hlap : intervalDomainM.laplacian (v t) yp =
        deriv (deriv (intervalDomainLift (v t))) y := rfl
    rw [hlap, ← hu, ← hv] at hpde
    linarith
  have hVSrc : ∀ y ∈ Ioo (0 : ℝ) 1,
      |p.ν * intervalDomainLift (u t) y ^ p.γ| ≤ B := by
    intro y hy
    have hyc := Ioo_subset_Icc_self hy
    have hUy : 0 ≤ intervalDomainLift (u t) y := huMin.trans (hlo y hyc)
    have hp := Real.rpow_le_rpow hUy (hhi y hyc) p.hγ.le
    have hnn : 0 ≤ p.ν * intervalDomainLift (u t) y ^ p.γ :=
      mul_nonneg p.hν.le (Real.rpow_nonneg hUy _)
    rw [abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left hp p.hν.le
  have hVupper := elliptic_sup_bound (w := intervalDomainLift (v t))
    (Src := fun y => p.ν * intervalDomainLift (u t) y ^ p.γ)
    (μ := p.μ) (B := B) p.hμ hVcont hVd1 hVd2 hVPDE hVSrc
    (hNeu t ht).2.1 (hNeu t ht).2.2
  intro x hx
  have hvR :=
    Chemotaxis.Paper2.IntervalDomainM.solution_v_eq_resolver_pointwise_IccM
      hsol ht hx
  have hlower : p.ν * uMin ^ p.γ / p.μ ≤
      intervalDomainLift (v t) x := by
    change c0 / p.μ ≤ intervalDomainLift (v t) x
    rw [← hvR]
    exact hRlower ⟨x, hx⟩
  have hupper : intervalDomainLift (v t) x ≤
      p.ν * uMax ^ p.γ / p.μ := by
    change intervalDomainLift (v t) x ≤ B / p.μ
    exact hVupper x hx
  have hgradR := intervalDomain_resolverGradient_abs_le_power_oscillation
    p huMin hUcont hlo hhi hx
  have hgradEq :=
    Chemotaxis.Paper2.IntervalDomainM.solution_lift_v_deriv_eq_resolverGrad_IccM
      hsol ht hx
  rw [hgradEq]
  exact ⟨hlower, hupper, hgradR⟩
