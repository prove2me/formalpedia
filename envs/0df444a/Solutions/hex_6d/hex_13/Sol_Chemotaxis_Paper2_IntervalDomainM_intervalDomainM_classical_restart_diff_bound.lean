-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainM.intervalDomainM_classical_restart_diff_bound
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:33:41.153067+00:00
-- url     : https://prove2.me/submissions/6f8ce184-bf6c-431a-aafa-e6d7c7c2aaf2

import Definitions.hex_fb.hex_de.Def_Chemotaxis_Paper2_IntervalChiNegTrajBanach
import Definitions.hex_28.hex_e7.Def_Chemotaxis_Paper2_IntervalDomainMClassicalRestartPointwise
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
import Theorems.hex_67.hex_76.Thm_Chemotaxis_Paper2_IntervalDomainMConjugateMapBounds_intervalConjugateDuhamelMapM_diff_bound_of_positive_cone
import Theorems.hex_1f.hex_7b.Thm_Chemotaxis_Paper2_IntervalDomainM_semigroupRestartDuhamelM_continuousOn_IccM
import Theorems.hex_3e.hex_17.Thm_Chemotaxis_Paper2_IntervalDomainM_solution_v_rawCoeff_ellipticM

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open MeasureTheory Set
open scoped Topology Interval
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
open Chemotaxis.IntervalDomain
open Chemotaxis.PDE
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator intervalNeumannFullKernel)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator conjugateDuhamel_sup_bound conjugateDuhamel_diff_sup_bound)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalPositiveFloorNonlinearLipschitz (powerLip powerLip_nonneg)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant heatGradientLinftyLinftyConstant_nonneg)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 in
theorem chemFluxMLipschitzConstant_nonneg
    (p : CM2Params) {c M : ℝ} (hc : 0 < c) (hcM : c ≤ M) :
    0 ≤ chemFluxMLipschitzConstant p c M := by
  have hM : 0 ≤ M := hc.le.trans hcM
  have hLm : 0 ≤ powerLip p.m c M := powerLip_nonneg p.hm hc hcM
  have hLγ : 0 ≤ powerLip p.γ c M := powerLip_nonneg p.hγ hc hcM
  unfold chemFluxMLipschitzConstant
  have hBG : 0 ≤ Real.sqrt (∑' k : ℕ,
      (intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * M ^ p.γ)) := by
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num)
        (mul_nonneg p.hν.le (Real.rpow_nonneg hM _)))
  have hLG : 0 ≤ Real.sqrt (∑' k : ℕ,
      (intervalNeumannResolverGradWeight p k) ^ 2) *
        (2 * (p.ν * powerLip p.γ c M)) := by
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) (mul_nonneg p.hν.le hLγ))
  have hLR : 0 ≤ Real.sqrt (∑' k : ℕ,
      (intervalNeumannResolverWeight p k) ^ 2) *
        (2 * (p.ν * powerLip p.γ c M)) := by
    exact mul_nonneg (Real.sqrt_nonneg _)
      (mul_nonneg (by norm_num) (mul_nonneg p.hν.le hLγ))
  exact add_nonneg
    (add_nonneg (mul_nonneg hLm hBG)
      (mul_nonneg (Real.rpow_nonneg hM _) hLG))
    (mul_nonneg
      (mul_nonneg
        (mul_nonneg (Real.rpow_nonneg hM _) hBG) p.hβ) hLR)
end Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
end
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalGradientDuhamelMap (logisticLifted)
open Chemotaxis.IntervalConjugateDuhamelMap (intervalConjugateKernelOperator)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (chemFluxMLifted intervalConjugateDuhamelMapM chemFluxMLifted_uncurry_measurable)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem classicalRestartTrajectoryM_eq
    {a h r : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    (hr : r ∈ Icc (0 : ℝ) h) :
    classicalRestartTrajectoryM a h u r = u (a + r) := by
  funext x
  simp [classicalRestartTrajectoryM, restartTimeClamp_eq_self hr]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem classicalRestartTrajectoryM_hasContinuousSlices
    {p : CM2Params} {T a h : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T) :
    HasContinuousSlices h (classicalRestartTrajectoryM a h u) := by
  intro r _ _
  have hfield := restartField_continuous hsol ha hh hahT u (Or.inl rfl)
  have hcomp : Continuous (fun x : intervalDomainPoint =>
      restartField a h u r x.1) :=
    hfield.comp (continuous_const.prodMk continuous_subtype_val)
  have heq : (fun x : intervalDomainPoint => restartField a h u r x.1) =
      classicalRestartTrajectoryM a h u r := by
    funext x
    simp [restartField, classicalRestartTrajectoryM, clamp01_eq_self x.2,
      intervalDomainLift]
  rwa [heq] at hcomp
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem classicalRestartTrajectoryM_hasJointMeasurability
    {p : CM2Params} {T a h : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T) :
    HasJointMeasurability (classicalRestartTrajectoryM a h u) := by
  have hfield := (restartField_continuous hsol ha hh hahT
    u (Or.inl rfl)).measurable
  have heq : (fun q : ℝ × ℝ =>
      intervalDomainLift (classicalRestartTrajectoryM a h u q.1) q.2) =
      fun q : ℝ × ℝ =>
        if q.2 ∈ Icc (0 : ℝ) 1 then restartField a h u q.1 q.2 else 0 := by
    funext q
    by_cases hq : q.2 ∈ Icc (0 : ℝ) 1
    · simp [intervalDomainLift, hq, classicalRestartTrajectoryM,
        restartField, clamp01_eq_self hq]
    · simp [intervalDomainLift, hq]
  unfold HasJointMeasurability
  rw [heq]
  exact Measurable.ite (measurableSet_Icc.preimage measurable_snd)
    hfield measurable_const
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- On the physical restart rectangle, the classical general-`m` flux is the
resolver-based flux used by the faithful conjugate mild map. -/
theorem restartFluxM_eq_chemFluxMLifted_restartTrajectoryM
    {p : CM2Params} {T a h r y : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hr : r ∈ Icc (0 : ℝ) h) (hy : y ∈ Icc (0 : ℝ) 1) :
    restartFluxM p a h u v r y =
      chemFluxMLifted p (classicalRestartTrajectoryM a h u r) y := by
  have ht : a + r ∈ Ioo (0 : ℝ) T := by
    constructor
    · linarith [hr.1]
    · exact lt_of_le_of_lt
        (by simpa [add_comm] using add_le_add_left hr.2 a) hahT
  have hgrad := solution_lift_v_deriv_eq_resolverGrad_IccM hsol ht hy
  have htraj : classicalRestartTrajectoryM a h u r = u (a + r) :=
    classicalRestartTrajectoryM_eq hr
  rcases eq_or_lt_of_le hy.1 with rfl | hy0
  · have hzero := Chemotaxis.Paper2.resolverGradReal_zero p (u (a + r))
    unfold restartFluxM chemFluxMLifted
    rw [restartField_eq_physical hr (by constructor <;> norm_num),
      restartChemGrad_eq_deriv hsol ha hh hahT hr (by constructor <;> norm_num),
      hgrad, htraj, hzero]
    simp
  · rcases eq_or_lt_of_le hy.2 with rfl | hy1
    · have hzero := Chemotaxis.Paper2.resolverGradReal_one p (u (a + r))
      unfold restartFluxM chemFluxMLifted
      rw [restartField_eq_physical hr (by constructor <;> norm_num),
        restartChemGrad_eq_deriv hsol ha hh hahT hr (by constructor <;> norm_num),
        hgrad, htraj, hzero]
      simp
    · have hyIoo : y ∈ Ioo (0 : ℝ) 1 := ⟨hy0, hy1⟩
      have hvalue := solution_v_eq_resolver_pointwiseM hsol ht hyIoo
      unfold restartFluxM chemFluxMLifted
      rw [restartField_eq_physical hr hy, restartField_eq_physical hr hy,
        restartChemGrad_eq_deriv hsol ha hh hahT hr hy, hgrad, htraj]
      simp only [intervalDomainLift, hy, dif_pos]
      rw [hvalue]
      simp [intervalDomainLift, hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem restartLogisticM_eq_logisticLifted_restartTrajectoryM
    {p : CM2Params} {a h r y : ℝ}
    {u : ℝ → intervalDomainPoint → ℝ}
    (hr : r ∈ Icc (0 : ℝ) h) (hy : y ∈ Icc (0 : ℝ) 1) :
    restartLogisticM p a h u r y =
      logisticLifted p (classicalRestartTrajectoryM a h u r) y := by
  rw [restartLogisticM_eq_physical hr hy,
    classicalRestartTrajectoryM_eq hr]
  simp [logisticLifted, logisticLiftedM,
    Chemotaxis.IntervalDomainExistence.intervalLogisticSource,
    intervalDomainLift, hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalConjugateKernelOperator_congr_on_IccM
    {t x : ℝ} {f g : ℝ → ℝ} (hfg : EqOn f g (Icc (0 : ℝ) 1)) :
    intervalConjugateKernelOperator t f x =
      intervalConjugateKernelOperator t g x := by
  unfold intervalConjugateKernelOperator
  congr 1
  apply integral_congr_ae
  filter_upwards
    [(ae_restrict_mem measurableSet_Icc :
      ∀ᵐ y : ℝ ∂volume.restrict (Icc (0 : ℝ) 1), y ∈ Icc (0 : ℝ) 1)]
    with y hy
  rw [hfg hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalFullSemigroupOperator_congr_on_IccM
    {t x : ℝ} {f g : ℝ → ℝ} (hfg : EqOn f g (Icc (0 : ℝ) 1)) :
    intervalFullSemigroupOperator t f x = intervalFullSemigroupOperator t g x := by
  unfold intervalFullSemigroupOperator
  apply integral_congr_ae
  filter_upwards
    [(ae_restrict_mem measurableSet_Icc :
      ∀ᵐ y : ℝ ∂volume.restrict (Icc (0 : ℝ) 1), y ∈ Icc (0 : ℝ) 1)]
    with y hy
  rw [hfg hy]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The physical restart candidate is the faithful general-`m` conjugate map
evaluated on the clamped relative-time trajectory. -/
theorem semigroupRestartDuhamelM_eq_intervalConjugateDuhamelMapM
    {p : CM2Params} {T a h r : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hr : r ∈ Icc (0 : ℝ) h) (x : intervalDomainPoint) :
    semigroupRestartDuhamelM p a h u v r x.1 =
      intervalConjugateDuhamelMapM p (u a)
        (classicalRestartTrajectoryM a h u) r x := by
  unfold semigroupRestartDuhamelM restartChemDuhamelM
    restartLogisticDuhamelM intervalConjugateDuhamelMapM
  have hchem :
      (∫ s in (0 : ℝ)..r,
        intervalConjugateKernelOperator (r - s)
          (restartFluxM p a h u v s) x.1) =
      ∫ s in (0 : ℝ)..r,
        intervalConjugateKernelOperator (r - s)
          (chemFluxMLifted p (classicalRestartTrajectoryM a h u s)) x.1 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hr.1] at hs
    apply intervalConjugateKernelOperator_congr_on_IccM
    intro y hy
    exact restartFluxM_eq_chemFluxMLifted_restartTrajectoryM
      hsol ha hh hahT ⟨hs.1, hs.2.trans hr.2⟩ hy
  have hlog :
      (∫ s in (0 : ℝ)..r,
        intervalFullSemigroupOperator (r - s)
          (restartLogisticM p a h u s) x.1) =
      ∫ s in (0 : ℝ)..r,
        intervalFullSemigroupOperator (r - s)
          (logisticLifted p (classicalRestartTrajectoryM a h u s)) x.1 := by
    apply intervalIntegral.integral_congr
    intro s hs
    rw [Set.uIcc_of_le hr.1] at hs
    apply intervalFullSemigroupOperator_congr_on_IccM
    intro y hy
    exact restartLogisticM_eq_logisticLifted_restartTrajectoryM
      ⟨hs.1, hs.2.trans hr.2⟩ hy
  rw [hchem, hlog]
  ring
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The a.e. physical restart identity upgrades to pointwise equality on the
closed interval. -/
theorem intervalDomainM_classical_bform_restart_pointwise
    {p : CM2Params} {T a h r : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ha : 0 < a) (hh : 0 ≤ h) (hahT : a + h < T)
    (hr0 : 0 < r) (hrh : r ≤ h) :
    ∀ x : intervalDomainPoint,
      u (a + r) x =
        intervalConjugateDuhamelMapM p (u a)
          (classicalRestartTrajectoryM a h u) r x := by
  have hae := semigroupRestartDuhamelM_ae_eq_solution
    hsol ha hh hahT hr0 hrh
  rw [MeasureTheory.restrict_Ioc_eq_restrict_Icc] at hae
  have hcand := semigroupRestartDuhamelM_continuousOn_IccM
    hsol ha hh hahT hr0 hrh
  have ht : a + r ∈ Ioo (0 : ℝ) T := by
    constructor
    · linarith
    · exact lt_of_le_of_lt (by linarith [hrh]) hahT
  have huslice : ContinuousOn (intervalDomainLift (u (a + r)))
      (Icc (0 : ℝ) 1) :=
    (hsol.regularity.2.2.2.2.1 (a + r) ht).1.1.continuousOn
  have heqOn : EqOn (semigroupRestartDuhamelM p a h u v r)
      (intervalDomainLift (u (a + r))) (Icc (0 : ℝ) 1) := by
    refine MeasureTheory.Measure.eqOn_of_ae_eq hae hcand huslice ?_
    rw [interior_Icc, closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  intro x
  have hx := heqOn x.2
  have hmap := semigroupRestartDuhamelM_eq_intervalConjugateDuhamelMapM
    hsol ha hh hahT ⟨hr0.le, hrh⟩ x
  rw [hmap] at hx
  simpa [intervalDomainLift, x.2] using hx.symm
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
noncomputable section
namespace Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalDuhamelIntegrability (continuousOn_aestronglyMeasurable_intervalMeasure
  intervalFullSemigroupOperator_diff_Linfty_of_integrable)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (intervalConjugateDuhamelMapM)
open Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
open Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem classical_slice_lift_bounded_integrable
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Ioo (0 : ℝ) T) :
    ∃ M : ℝ, 0 ≤ M ∧
      (∀ y : ℝ, |intervalDomainLift (u t) y| ≤ M) ∧
      Integrable (intervalDomainLift (u t)) (intervalMeasure 1) := by
  obtain ⟨B, hB⟩ := solution_slice_abs_bddAbove hsol ht
  refine ⟨max B 0, le_max_right _ _, ?_, ?_⟩
  · intro y
    by_cases hy : y ∈ Icc (0 : ℝ) 1
    · have hle : |u t ⟨y, hy⟩| ≤ B := hB ⟨⟨y, hy⟩, rfl⟩
      rw [intervalDomainLift, dif_pos hy]
      exact hle.trans (le_max_left _ _)
    · rw [intervalDomainLift, dif_neg hy, abs_zero]
      exact le_max_right _ _
  · have hcont := solution_lift_continuousOn_Icc hsol ht
    have hmeas : AEStronglyMeasurable (intervalDomainLift (u t))
        (intervalMeasure 1) :=
      continuousOn_aestronglyMeasurable_intervalMeasure hcont
    exact Chemotaxis.IntervalDomain.intervalMeasure_integrable_of_abs_bound
      (M := max B 0) hmeas (by
        intro y
        by_cases hy : y ∈ Icc (0 : ℝ) 1
        · have hle : |u t ⟨y, hy⟩| ≤ B := hB ⟨⟨y, hy⟩, rfl⟩
          rw [intervalDomainLift, dif_pos hy]
          exact hle.trans (le_max_left B (0 : ℝ))
        · rw [intervalDomainLift, dif_neg hy, abs_zero]
          exact le_max_right _ _)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem lift_sub_bound_of_slice_sub_bound
    {f g : intervalDomainPoint → ℝ} {e : ℝ} (he : 0 ≤ e)
    (hfg : ∀ x, |f x - g x| ≤ e) :
    ∀ y : ℝ, |intervalDomainLift f y - intervalDomainLift g y| ≤ e := by
  intro y
  by_cases hy : y ∈ Icc (0 : ℝ) 1
  · simpa [intervalDomainLift, hy] using hfg ⟨y, hy⟩
  · simp [intervalDomainLift, hy, he]
end Chemotaxis.Paper2.IntervalDomainM
end
end

open Chemotaxis.PDE
open Chemotaxis.Paper2
open MeasureTheory Set Filter Topology
open scoped Topology Interval
open Chemotaxis.IntervalDomain
open Chemotaxis
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.IntervalMildPicard (HasContinuousSlices HasJointMeasurability)
open Chemotaxis.IntervalNeumannFullKernel (intervalFullSemigroupOperator)
open Chemotaxis.IntervalDuhamelIntegrability (continuousOn_aestronglyMeasurable_intervalMeasure
  intervalFullSemigroupOperator_diff_Linfty_of_integrable)
open Chemotaxis.HeatKernelGradientEstimates (heatGradientLinftyLinftyConstant_nonneg)
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap (intervalConjugateDuhamelMapM)
open Chemotaxis.Paper2.IntervalDomainMConjugateMapBounds
open Chemotaxis.Paper2.IntervalDomainM
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem solution
    {p : CM2Params} {T₁ T₂ a h c M CL e : ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → intervalDomainPoint → ℝ}
    (hsol₁ : IsPaper2ClassicalSolution intervalDomainM p T₁ u₁ v₁)
    (hsol₂ : IsPaper2ClassicalSolution intervalDomainM p T₂ u₂ v₂)
    (ha : 0 < a) (hh : 0 < h)
    (hahT₁ : a + h < T₁) (hahT₂ : a + h < T₂)
    (hc : 0 < c) (hcM : c ≤ M) (hCL : 0 ≤ CL)
    (hCL_lip : ∀ r s : ℝ, |r| ≤ M → |s| ≤ M →
      |r * (p.a - p.b * r ^ p.α) - s * (p.a - p.b * s ^ p.α)| ≤
        CL * |r - s|)
    (hub₁ : ∀ s, 0 < s → s ≤ h → ∀ x,
      |classicalRestartTrajectoryM a h u₁ s x| ≤ M)
    (huf₁ : ∀ s, 0 < s → s ≤ h → ∀ x,
      c ≤ classicalRestartTrajectoryM a h u₁ s x)
    (hub₂ : ∀ s, 0 < s → s ≤ h → ∀ x,
      |classicalRestartTrajectoryM a h u₂ s x| ≤ M)
    (huf₂ : ∀ s, 0 < s → s ≤ h → ∀ x,
      c ≤ classicalRestartTrajectoryM a h u₂ s x)
    (he : 0 ≤ e) (hdatum : ∀ x, |u₁ a x - u₂ a x| ≤ e)
    (hcontract :
      |p.χ₀| *
          (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
            (2 * Real.sqrt h) * chemFluxMLipschitzConstant p c M) +
        h * CL < 1) :
    ∀ r, 0 ≤ r → r ≤ h → ∀ x : intervalDomainPoint,
      |u₁ (a + r) x - u₂ (a + r) x| ≤
        e / (1 -
          (|p.χ₀| *
              (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
                (2 * Real.sqrt h) * chemFluxMLipschitzConstant p c M) +
            h * CL)) := by
  let q : ℝ :=
    |p.χ₀| *
        (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
          (2 * Real.sqrt h) * chemFluxMLipschitzConstant p c M) +
      h * CL
  have hq_nn : 0 ≤ q := by
    dsimp [q]
    exact add_nonneg
      (mul_nonneg (abs_nonneg _)
        (mul_nonneg
          (mul_nonneg
            heatGradientLinftyLinftyConstant_nonneg
            (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
          (chemFluxMLipschitzConstant_nonneg p hc hcM)))
      (mul_nonneg hh.le hCL)
  have hq_lt : q < 1 := by simpa [q] using hcontract
  let w₁ := classicalRestartTrajectoryM a h u₁
  let w₂ := classicalRestartTrajectoryM a h u₂
  have hw₁cont : Continuous (Function.uncurry w₁) := by
    have hfield := restartField_continuous hsol₁ ha hh.le hahT₁ u₁ (Or.inl rfl)
    have hcomp : Continuous (fun z : ℝ × intervalDomainPoint =>
        restartField a h u₁ z.1 z.2.1) :=
      hfield.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have heq : (fun z : ℝ × intervalDomainPoint =>
        restartField a h u₁ z.1 z.2.1) = Function.uncurry w₁ := by
      funext z
      change intervalDomainLift
          (u₁ (a + restartTimeClamp h z.1)) (clamp01 z.2.1) =
        u₁ (a + restartTimeClamp h z.1) z.2
      rw [clamp01_eq_self z.2.2]
      unfold intervalDomainLift
      split
      · apply congrArg (u₁ (a + restartTimeClamp h z.1))
        exact Subtype.ext rfl
      · rename_i hnot
        exact (hnot z.2.2).elim
    rwa [← heq]
  have hw₂cont : Continuous (Function.uncurry w₂) := by
    have hfield := restartField_continuous hsol₂ ha hh.le hahT₂ u₂ (Or.inl rfl)
    have hcomp : Continuous (fun z : ℝ × intervalDomainPoint =>
        restartField a h u₂ z.1 z.2.1) :=
      hfield.comp (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
    have heq : (fun z : ℝ × intervalDomainPoint =>
        restartField a h u₂ z.1 z.2.1) = Function.uncurry w₂ := by
      funext z
      change intervalDomainLift
          (u₂ (a + restartTimeClamp h z.1)) (clamp01 z.2.1) =
        u₂ (a + restartTimeClamp h z.1) z.2
      rw [clamp01_eq_self z.2.2]
      unfold intervalDomainLift
      split
      · apply congrArg (u₂ (a + restartTimeClamp h z.1))
        exact Subtype.ext rfl
      · rename_i hnot
        exact (hnot z.2.2).elim
    rwa [← heq]
  let F : ℝ × intervalDomainPoint → ℝ := fun z => |w₁ z.1 z.2 - w₂ z.1 z.2|
  let K : Set (ℝ × intervalDomainPoint) := Icc (0 : ℝ) h ×ˢ Set.univ
  have hK : IsCompact K := isCompact_Icc.prod isCompact_univ
  have hKne : K.Nonempty := by
    let x₀ : intervalDomainPoint := ⟨0, by constructor <;> norm_num⟩
    exact ⟨(0, x₀), ⟨by constructor <;> linarith, Set.mem_univ _⟩⟩
  have hFcont : Continuous F := (hw₁cont.sub hw₂cont).abs
  obtain ⟨zmax, hzmax, hmax⟩ := hK.exists_isMaxOn hKne hFcont.continuousOn
  let d : ℝ := F zmax
  have hd_nn : 0 ≤ d := abs_nonneg _
  have hd : ∀ s, 0 < s → s ≤ h → ∀ x,
      |w₁ s x - w₂ s x| ≤ d := by
    intro s hs hsh x
    have hz : (s, x) ∈ K := ⟨⟨hs.le, hsh⟩, Set.mem_univ x⟩
    simpa [d] using hmax hz
  have hw₁c : HasContinuousSlices h w₁ := by
    simpa [w₁] using
      classicalRestartTrajectoryM_hasContinuousSlices hsol₁ ha hh.le hahT₁
  have hw₂c : HasContinuousSlices h w₂ := by
    simpa [w₂] using
      classicalRestartTrajectoryM_hasContinuousSlices hsol₂ ha hh.le hahT₂
  have hw₁m : HasJointMeasurability w₁ := by
    simpa [w₁] using
      classicalRestartTrajectoryM_hasJointMeasurability hsol₁ ha hh.le hahT₁
  have hw₂m : HasJointMeasurability w₂ := by
    simpa [w₂] using
      classicalRestartTrajectoryM_hasJointMeasurability hsol₂ ha hh.le hahT₂
  have hd_main : d ≤ e + q * d := by
    by_cases hztime : zmax.1 = 0
    · have hw₁zero : w₁ 0 = u₁ a := by
        simpa [w₁] using
          (classicalRestartTrajectoryM_eq
            (a := a) (h := h) (u := u₁) ⟨le_rfl, hh.le⟩)
      have hw₂zero : w₂ 0 = u₂ a := by
        simpa [w₂] using
          (classicalRestartTrajectoryM_eq
            (a := a) (h := h) (u := u₂) ⟨le_rfl, hh.le⟩)
      have hde : d ≤ e := by
        dsimp [d, F]
        rw [hztime, hw₁zero, hw₂zero]
        exact hdatum zmax.2
      nlinarith [mul_nonneg hq_nn hd_nn]
    · have hzpos : 0 < zmax.1 :=
        lt_of_le_of_ne hzmax.1.1 (Ne.symm hztime)
      have hzle : zmax.1 ≤ h := hzmax.1.2
      have hrestart₁ := intervalDomainM_classical_bform_restart_pointwise
        hsol₁ ha hh.le hahT₁ hzpos hzle zmax.2
      have hrestart₂ := intervalDomainM_classical_bform_restart_pointwise
        hsol₂ ha hh.le hahT₂ hzpos hzle zmax.2
      have hmap := intervalConjugateDuhamelMapM_diff_bound_of_positive_cone
        p (u₀ := u₁ a) hh hc hcM hCL hCL_lip
        (by simpa [w₁] using hub₁) (by simpa [w₁] using huf₁)
        (by simpa [w₂] using hub₂) (by simpa [w₂] using huf₂)
        hw₁c hw₂c hw₁m hw₂m hd hzpos hzle zmax.2
      obtain ⟨M₁, hM₁, hb₁, hi₁⟩ :=
        classical_slice_lift_bounded_integrable hsol₁
          (show a ∈ Ioo (0 : ℝ) T₁ by constructor <;> linarith)
      obtain ⟨M₂, hM₂, hb₂, hi₂⟩ :=
        classical_slice_lift_bounded_integrable hsol₂
          (show a ∈ Ioo (0 : ℝ) T₂ by constructor <;> linarith)
      have hsemigroup :
          |intervalFullSemigroupOperator zmax.1 (intervalDomainLift (u₁ a)) zmax.2.1 -
              intervalFullSemigroupOperator zmax.1 (intervalDomainLift (u₂ a)) zmax.2.1| ≤ e :=
        intervalFullSemigroupOperator_diff_Linfty_of_integrable
          hzpos hi₁ hi₂ hM₁ hb₁ hM₂ hb₂ he
            (lift_sub_bound_of_slice_sub_bound he hdatum) zmax.2.1
      have hmapDatum :
          |intervalConjugateDuhamelMapM p (u₁ a) w₂ zmax.1 zmax.2 -
              intervalConjugateDuhamelMapM p (u₂ a) w₂ zmax.1 zmax.2| ≤ e := by
        calc
          _ = |intervalFullSemigroupOperator zmax.1
                (intervalDomainLift (u₁ a)) zmax.2.1 -
              intervalFullSemigroupOperator zmax.1
                (intervalDomainLift (u₂ a)) zmax.2.1| := by
              dsimp [intervalConjugateDuhamelMapM]
              congr 1; ring
          _ ≤ e := hsemigroup
      have hactual :
          |u₁ (a + zmax.1) zmax.2 - u₂ (a + zmax.1) zmax.2| ≤ q * d + e := by
        rw [hrestart₁, hrestart₂]
        calc
          _ = |(intervalConjugateDuhamelMapM p (u₁ a) w₁ zmax.1 zmax.2 -
                  intervalConjugateDuhamelMapM p (u₁ a) w₂ zmax.1 zmax.2) +
                (intervalConjugateDuhamelMapM p (u₁ a) w₂ zmax.1 zmax.2 -
                  intervalConjugateDuhamelMapM p (u₂ a) w₂ zmax.1 zmax.2)| := by
              congr 1; ring
          _ ≤ |intervalConjugateDuhamelMapM p (u₁ a) w₁ zmax.1 zmax.2 -
                  intervalConjugateDuhamelMapM p (u₁ a) w₂ zmax.1 zmax.2| +
                |intervalConjugateDuhamelMapM p (u₁ a) w₂ zmax.1 zmax.2 -
                  intervalConjugateDuhamelMapM p (u₂ a) w₂ zmax.1 zmax.2| :=
              abs_add_le _ _
          _ ≤ q * d + e := by
              simpa [q] using add_le_add hmap hmapDatum
      simpa [d, F, w₁, w₂, classicalRestartTrajectoryM,
        restartTimeClamp_eq_self ⟨hzpos.le, hzle⟩, add_comm] using hactual
  have hd_bound : d ≤ e / (1 - q) := by
    apply (le_div_iff₀ (sub_pos.mpr hq_lt)).2
    nlinarith
  intro r hr0 hrh x
  by_cases hr : r = 0
  · subst r
    have hz : ((0 : ℝ), x) ∈ K :=
      ⟨⟨le_rfl, hh.le⟩, Set.mem_univ x⟩
    have hle0 : |w₁ 0 x - w₂ 0 x| ≤ d := by
      simpa [d] using hmax hz
    simpa [q, w₁, w₂, classicalRestartTrajectoryM,
      restartTimeClamp_eq_self ⟨le_rfl, hh.le⟩] using hle0.trans hd_bound
  · have hrpos : 0 < r := lt_of_le_of_ne hr0 (Ne.symm hr)
    have hle : |w₁ r x - w₂ r x| ≤ d := hd r hrpos hrh x
    simpa [q, w₁, w₂, classicalRestartTrajectoryM,
      restartTimeClamp_eq_self ⟨hr0, hrh⟩] using hle.trans hd_bound
