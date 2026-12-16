-- Prove2me | solution 1 for Chemotaxis.Paper3.intervalDomainM_chiNonpos_uniform_u_converges
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:55:07.381069+00:00
-- url     : https://prove2.me/submissions/0b6dc3db-4c14-4320-952c-a9f3731c7827

import Definitions.hex_fb.hex_de.Def_Chemotaxis_Paper2_IntervalChiNegTrajBanach
import Definitions.hex_28.hex_e7.Def_Chemotaxis_Paper2_IntervalDomainMClassicalRestartPointwise
import Definitions.hex_dd.hex_c8.Def_Chemotaxis_Paper2_IntervalDomainMConjugateMildHolderBootstrap
import Definitions.hex_a6.hex_49.Def_Chemotaxis_Paper3_IntervalDomainNegativeSensitivityMassConvergence
import Definitions.hex_c6.hex_af.Def_Chemotaxis_Paper3_IntervalDomainTailReactionCoercivity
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
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Analysis.MeanInequalities
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Normed.Group.AddCircle
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.ODE.PicardLindelof
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.PoissonSummation
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.MulExpNegMulSq
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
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
import Mathlib.Topology.MetricSpace.UniformConvergence
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.LiminfLimsup
import Mathlib.Topology.Sequences
import Mathlib.Topology.TietzeExtension
import Mathlib.Topology.UniformSpace.Ascoli
import Mathlib.Topology.UniformSpace.HeineCantor
import Mathlib.Topology.UniformSpace.UniformApproximation
import Theorems.hex_1f.hex_7b.Thm_Chemotaxis_Paper2_IntervalDomainM_semigroupRestartDuhamelM_continuousOn_IccM
import Theorems.hex_3e.hex_17.Thm_Chemotaxis_Paper2_IntervalDomainM_solution_v_rawCoeff_ellipticM
import Theorems.hex_9f.hex_48.Thm_Chemotaxis_Paper3_intervalDomainM_chiNonpos_eventually_mass_ge_capacity_sub
import Theorems.hex_e8.hex_0b.Thm_Chemotaxis_Paper3_intervalDomainM_chiNonpos_supNorm_decay_if_above_capacity_add
import Theorems.hex_da.hex_7c.Thm_Chemotaxis_Paper3_interval_holder_mass_lower_of_sSup_ge_half

set_option maxSynthPendingDepth 3

section
open Filter Topology
namespace Chemotaxis.Paper3
open Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma positiveEquilibrium_fst_pos
    (p : CM2Params) (hab : 0 < p.a ∧ 0 < p.b) :
    0 < (positiveEquilibrium p hab).1 := by
  change 0 < (p.a / p.b) ^ (1 / p.α)
  exact Real.rpow_pos_of_pos (div_pos hab.1 hab.2) _
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma PositiveGlobalBoundedSolution.classical
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v) :
    IsPaper2GlobalClassicalSolution D p u v :=
  h.1
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma PositiveGlobalBoundedSolution.bounded
    {D : BoundedDomainData} {p : CM2Params} {u v : ℝ → D.Point → ℝ}
    (h : PositiveGlobalBoundedSolution D p u v) :
    IsPaper2Bounded D u :=
  h.2.1
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem solution_lift_pos_Icc
    {p : CM2Params} {T t : ℝ}
    {u v : ℝ → intervalDomain.Point → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    ∀ x ∈ Set.Icc (0 : ℝ) 1, 0 < intervalDomainLift (u t) x := by
  intro x hx
  exact (u_pos hsol ht.1 ht.2 ⟨x, hx⟩).trans_eq
    (intervalDomainLift_apply_of_mem (u t) hx).symm
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem lift_continuousOn_Icc_of_continuous
    {f : intervalDomainPoint → ℝ} (hf : Continuous f) :
    ContinuousOn (intervalDomainLift f) (Set.Icc (0 : ℝ) 1) := by
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Set.Icc (0 : ℝ) 1).domRestrict (intervalDomainLift f) = f := by
    funext ⟨y, hy⟩
    simp only [Set.domRestrict_apply, intervalDomainLift]
    split_ifs
    exact congr_arg f (Subtype.ext rfl)
  rw [heq]
  exact hf
end
end Chemotaxis.Paper2.IntervalDomainM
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
/-- A faithful positive classical branch has a uniform positive lower bound
and a uniform absolute upper bound on every compact positive-time slab. -/
theorem intervalDomainM_u_two_sided_on_compact
    {p : CM2Params} {T s t : ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (hs : 0 < s) (hst : s ≤ t) (htT : t < T) :
    ∃ c M : ℝ, 0 < c ∧ c ≤ M ∧
      ∀ τ ∈ Icc s t, ∀ x : intervalDomainPoint,
        c ≤ u τ x ∧ |u τ x| ≤ M := by
  classical
  let K : Set (ℝ × ℝ) := Icc s t ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hKne : K.Nonempty :=
    ⟨(s, 0), ⟨Set.left_mem_Icc.mpr hst, by constructor <;> norm_num⟩⟩
  have hsub : K ⊆ Ioo (0 : ℝ) T ×ˢ Icc (0 : ℝ) 1 := by
    rintro ⟨τ, y⟩ ⟨hτ, hy⟩
    exact ⟨⟨hs.trans_le hτ.1, hτ.2.trans_lt htT⟩, hy⟩
  have hfield : ContinuousOn
      (Function.uncurry (fun (τ : ℝ) (y : ℝ) => intervalDomainLift (u τ) y))
      K := (hsol.regularity.2.2.2.2.2.2.1).mono hsub
  obtain ⟨qmin, hqmin, hmin⟩ := hK.exists_isMinOn hKne hfield
  obtain ⟨qmax, hqmax, hmax⟩ := hK.exists_isMaxOn hKne hfield.abs
  set c : ℝ := intervalDomainLift (u qmin.1) qmin.2 with hcdef
  set B : ℝ := |intervalDomainLift (u qmax.1) qmax.2| with hBdef
  set M : ℝ := max c B with hMdef
  have hc : 0 < c := by
    rw [hcdef]
    exact solution_lift_pos_Icc hsol
      ⟨hs.trans_le hqmin.1.1, hqmin.1.2.trans_lt htT⟩ qmin.2 hqmin.2
  have hcM : c ≤ M := by rw [hMdef]; exact le_max_left _ _
  refine ⟨c, M, hc, hcM, ?_⟩
  intro τ hτ x
  have hz : (τ, x.1) ∈ K := ⟨hτ, x.2⟩
  have hlo : c ≤ intervalDomainLift (u τ) x.1 := by
    rw [hcdef]
    exact isMinOn_iff.mp hmin (τ, x.1) hz
  have hup : |intervalDomainLift (u τ) x.1| ≤ M := by
    have hB : |intervalDomainLift (u τ) x.1| ≤ B := by
      rw [hBdef]
      exact isMaxOn_iff.mp hmax (τ, x.1) hz
    exact hB.trans (by rw [hMdef]; exact le_max_right _ _)
  constructor
  · simpa [intervalDomainLift, x.2] using hlo
  · simpa [intervalDomainLift, x.2] using hup
end Chemotaxis.Paper2.IntervalDomainM
end
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
attribute [local instance] Chemotaxis.Paper3.intervalDomainTailReactionMetricSpace
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A continuous function on the closed unit interval has an interval-
integrable zero extension. -/
theorem intervalDomainLift_intervalIntegrable_of_continuous
    (f : C(intervalDomainPoint, ℝ)) :
    IntervalIntegrable (intervalDomainLift f) volume (0 : ℝ) 1 := by
  apply ContinuousOn.intervalIntegrable_of_Icc (by norm_num)
  rw [continuousOn_iff_continuous_domRestrict]
  have heq : (Set.Icc (0 : ℝ) 1).domRestrict (intervalDomainLift f) = f := by
    funext x
    simp [intervalDomainLift]
    rfl
  rw [heq]
  exact f.continuous
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
noncomputable section
attribute [local instance] Chemotaxis.Paper3.intervalDomainNegativeMassConvergenceMetricSpace
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Integration over the concrete unit interval commutes with subtracting a
continuous profile from a constant. -/
theorem intervalDomain_integral_const_sub
    (z : ℝ) (f : C(intervalDomainPoint, ℝ)) :
    intervalDomain.integral (fun x => z - f x) =
      z - intervalDomain.integral f := by
  unfold intervalDomain intervalDomainIntegral
  calc
    (∫ x in (0 : ℝ)..1,
        intervalDomainLift (fun y => z - f y) x) =
        ∫ x in (0 : ℝ)..1, z - intervalDomainLift f x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at hx
      simp [intervalDomainLift, hx]
    _ = (∫ _x in (0 : ℝ)..1, z) -
        ∫ x in (0 : ℝ)..1, intervalDomainLift f x := by
      rw [intervalIntegral.integral_sub intervalIntegrable_const
        (intervalDomainLift_intervalIntegrable_of_continuous f)]
    _ = z - ∫ x in (0 : ℝ)..1, intervalDomainLift f x := by simp
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise absolute control bounds the concrete interval supremum norm. -/
theorem intervalDomain_supNorm_le_of_pointwise_abs_le
    {f : intervalDomainPoint → ℝ} {K : ℝ}
    (h : ∀ x, |f x| ≤ K) :
    intervalDomain.supNorm f ≤ K := by
  unfold intervalDomain intervalDomainSupNorm
  let x₀ : intervalDomainPoint := ⟨0, ⟨by norm_num, by norm_num⟩⟩
  have hne : (Set.range fun x : intervalDomainPoint => |f x|).Nonempty :=
    ⟨|f x₀|, Set.mem_range_self x₀⟩
  exact csSup_le hne (by
    rintro _ ⟨x, rfl⟩
    exact h x)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A pointwise bounded interval supremum norm is nonnegative. -/
theorem intervalDomain_supNorm_nonneg_of_pointwise_abs_bounded
    {f : intervalDomainPoint → ℝ} {K : ℝ}
    (h : ∀ x, |f x| ≤ K) :
    0 ≤ intervalDomain.supNorm f := by
  unfold intervalDomain intervalDomainSupNorm
  have hbdd : BddAbove (Set.range fun x : intervalDomainPoint => |f x|) :=
    ⟨K, by rintro _ ⟨x, rfl⟩; exact h x⟩
  let x₀ : intervalDomainPoint := ⟨0, ⟨by norm_num, by norm_num⟩⟩
  exact (abs_nonneg (f x₀)).trans (le_csSup hbdd (Set.mem_range_self x₀))
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
namespace Chemotaxis.Paper3
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis.Paper2.IntervalDomainM
open Chemotaxis.Paper2.IntervalDomainMConjugateDuhamelMap
open Chemotaxis.Paper2.IntervalDomainMConjugatePicardFloorInhabit
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
 theorem intervalDomainM_abs_le_supNorm
    {f : intervalDomainPoint → ℝ}
    (hbdd : BddAbove (Set.range (fun x : intervalDomainPoint ↦ |f x|)))
    (x : intervalDomainPoint) :
    |f x| ≤ intervalDomainM.supNorm f := by
  change |f x| ≤ intervalDomainSupNorm f
  unfold intervalDomainSupNorm
  exact le_csSup hbdd ⟨x, rfl⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- A physical restart of a faithful general-`m` classical solution admits a
positive-strip conjugate mild solution.  Its ceiling is any supplied uniform
tail ceiling; only its floor is selected from the individual compact window. -/
theorem intervalDomainM_tailRestartMildData_exists
    (p : CM2Params)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hglobal : IsPaper2GlobalClassicalSolution intervalDomainM p u v)
    {a h M : ℝ} (ha : 0 < a) (hh : 0 < h) (hM : 0 < M)
    (hub : ∀ t, a ≤ t → intervalDomainM.supNorm (u t) ≤ M) :
    ∃ D : ConjugateMildSolutionDataM p (u a),
      D.T = h ∧ D.M = M ∧ D.u = classicalRestartTrajectoryM a h u := by
  let H : ℝ := a + h + 1
  have hH : 0 < H := by dsimp [H]; linarith
  have hahH : a + h < H := by dsimp [H]; linarith
  have hsol : IsPaper2ClassicalSolution intervalDomainM p H u v :=
    hglobal H hH
  obtain ⟨c, _B, hc, _hcB, htwo⟩ :=
    intervalDomainM_u_two_sided_on_compact hsol ha
      (by linarith : a ≤ a + h) hahH
  have hcM : c ≤ M := by
    let x0 : intervalDomainPoint := ⟨0, by constructor <;> norm_num⟩
    have hca : c ≤ u a x0 := (htwo a (by constructor <;> linarith) x0).1
    have hbdd := solution_slice_abs_bddAbove hsol
      (t := a) (by constructor <;> linarith : a ∈ Ioo (0 : ℝ) H)
    have hpoint := intervalDomainM_abs_le_supNorm hbdd x0
    exact hca.trans ((le_abs_self _).trans (hpoint.trans (hub a le_rfl)))
  let w := classicalRestartTrajectoryM a h u
  refine ⟨
    { T := h
      hT := hh
      M := M
      hM := hM
      c := c
      hc := hc
      u := w
      hmild := ?_
      hbound := ?_
      hfloor := ?_
      hcont := ?_
      hmeas := ?_
      datum_bound := ?_ }, rfl, rfl, rfl⟩
  · intro r hr0 hrh x
    have hpoint := intervalDomainM_classical_bform_restart_pointwise
      hsol ha hh.le hahH hr0 hrh x
    have hrmem : r ∈ Icc (0 : ℝ) h := ⟨hr0.le, hrh⟩
    have hw : w r x = u (a + r) x := by
      simpa [w] using congrFun (classicalRestartTrajectoryM_eq hrmem) x
    rw [hw]
    exact hpoint
  · intro r hr0 hrh x
    have hrmem : r ∈ Icc (0 : ℝ) h := ⟨hr0.le, hrh⟩
    have ht : a + r ∈ Ioo (0 : ℝ) H := by
      constructor
      · linarith
      · exact lt_of_le_of_lt (by linarith) hahH
    have hbdd := solution_slice_abs_bddAbove hsol ht
    have hpoint := intervalDomainM_abs_le_supNorm hbdd x
    have hw : w r x = u (a + r) x := by
      simpa [w] using congrFun (classicalRestartTrajectoryM_eq hrmem) x
    rw [hw]
    exact hpoint.trans (hub (a + r) (by linarith))
  · intro r hr0 hrh x
    have hrmem : r ∈ Icc (0 : ℝ) h := ⟨hr0.le, hrh⟩
    have hw : w r x = u (a + r) x := by
      simpa [w] using congrFun (classicalRestartTrajectoryM_eq hrmem) x
    rw [hw]
    exact (htwo (a + r) (by constructor <;> linarith) x).1
  · simpa [w] using classicalRestartTrajectoryM_hasContinuousSlices
      hsol ha hh.le hahH
  · simpa [w] using classicalRestartTrajectoryM_hasJointMeasurability
      hsol ha hh.le hahH
  · intro x
    have hbdd := solution_slice_abs_bddAbove hsol
      (t := a) (by constructor <;> linarith : a ∈ Ioo (0 : ℝ) H)
    exact (intervalDomainM_abs_le_supNorm hbdd x).trans (hub a le_rfl)
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Every bounded faithful general-`m` global orbit has one common spatial
Holder modulus on its positive-time tail.  The exponent is fixed at `1/2`;
the constant is independent of the window-specific positive floor. -/
theorem intervalDomainM_globalBounded_eventual_holder
    (p : CM2Params)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    ∃ T M G : ℝ, 0 < T ∧ 0 < M ∧ 0 ≤ G ∧
      (∀ t, T ≤ t → intervalDomainM.supNorm (u t) ≤ M) ∧
      ∀ t, T ≤ t → ∀ x y : intervalDomainPoint,
        |u t x - u t y| ≤ G * |x.1 - y.1| ^ ((1 : ℝ) / 2) := by
  rcases huv.bounded with ⟨M₀, hM₀⟩
  rcases eventually_atTop.1 hM₀ with ⟨T₀, hT₀⟩
  let M : ℝ := max M₀ 1
  let T : ℝ := max (T₀ + 1) 2
  let G : ℝ := conjugateMildMHolderConstant p M 1 ((1 : ℝ) / 2) 1
  have hM : 0 < M :=
    lt_of_lt_of_le zero_lt_one (le_max_right M₀ 1)
  have hT : 0 < T :=
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 2) (le_max_right (T₀ + 1) 2)
  have htail : ∀ t, T ≤ t → 0 ≤ G ∧ ∀ x y : intervalDomainPoint,
      |u t x - u t y| ≤ G * |x.1 - y.1| ^ ((1 : ℝ) / 2) := by
    intro t ht
    let a : ℝ := t - 1
    have ha : 0 < a := by
      dsimp [a, T] at *
      linarith [le_max_right (T₀ + 1) (2 : ℝ)]
    have hT₀a : T₀ ≤ a := by
      dsimp [a, T] at *
      linarith [le_max_left (T₀ + 1) (2 : ℝ)]
    have hub : ∀ s, a ≤ s → intervalDomainM.supNorm (u s) ≤ M := by
      intro s has
      exact (hT₀ s (le_trans hT₀a has)).trans (le_max_left M₀ 1)
    obtain ⟨D, hDT, hDM, hDu⟩ :=
      intervalDomainM_tailRestartMildData_exists p huv.classical ha
        (show (0 : ℝ) < 1 by norm_num) hM hub
    have huaBound : ∀ z, |intervalDomainLift (u a) z| ≤ D.M := by
      intro z
      by_cases hz : z ∈ Icc (0 : ℝ) 1
      · simpa [intervalDomainLift, hz, hDM]
          using D.datum_bound ⟨z, hz⟩
      · simp [intervalDomainLift, hz, hDM, hM.le]
    have huaMeas : AEStronglyMeasurable
        (intervalDomainLift (u a)) (intervalMeasure 1) := by
      have hH : 0 < a + 2 := by linarith
      have hsol := huv.classical (a + 2) hH
      exact
        (Chemotaxis.IntervalMildPicardThreshold.intervalDomainLift_measurable_of_continuous_prime
          (solutionSlice_continuous hsol ⟨ha, by linarith⟩)).aestronglyMeasurable
    have hlocal := conjugateMildM_positiveTime_holder_bound
      D huaBound huaMeas
        (θ := (1 : ℝ) / 2) (τ := 1) (by norm_num) (by norm_num) (by norm_num)
    rw [hDT, hDM] at hlocal
    refine ⟨by simpa [G] using hlocal.1, ?_⟩
    intro x y
    have hslice : D.u 1 = u t := by
      rw [hDu, classicalRestartTrajectoryM_eq
        (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num)]
      dsimp [a]
      congr 1
      ring
    have hxy := hlocal.2 1 ⟨le_rfl, le_rfl⟩ x y
    simpa [G, hslice] using hxy
  have hG : 0 ≤ G := (htail T le_rfl).1
  have hsup : ∀ t, T ≤ t → intervalDomainM.supNorm (u t) ≤ M := by
    intro t ht
    have hT₀t : T₀ ≤ t := by
      dsimp [T] at ht
      linarith [le_max_left (T₀ + 1) (2 : ℝ)]
    exact (hT₀ t hT₀t).trans (le_max_left M₀ 1)
  have hholder : ∀ t, T ≤ t → ∀ x y : intervalDomainPoint,
      |u t x - u t y| ≤ G * |x.1 - y.1| ^ ((1 : ℝ) / 2) :=
    fun t ht ↦ (htail t ht).2
  exact ⟨T, M, G, hT, hM, hG, hsup, hholder⟩
end
end Chemotaxis.Paper3
end

section
open Chemotaxis.Paper2
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain Chemotaxis.Paper2
open Chemotaxis.MinPersistenceAtoms
namespace Chemotaxis.Paper3
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Pointwise absolute control by the supremum norm for a faithful slice. -/
theorem abs_lift_le_supNorm_M
    {p : CM2Params} {T : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    {τ : ℝ} (hτ : τ ∈ Set.Ioo (0 : ℝ) T)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |intervalDomainLift (u τ) y| ≤ intervalDomainSupNorm (u τ) := by
  have hcont : ContinuousOn (intervalDomainLift (u τ)) (Set.Icc (0 : ℝ) 1) :=
    Chemotaxis.Paper2.IntervalDomainM.solution_lift_continuousOn_Icc hsol hτ
  have hc : Continuous (u τ) := by
    have := hcont.comp_continuous (continuous_subtype_val)
      (fun x : intervalDomainPoint => x.2)
    exact this.congr (fun x => by simp [Function.comp, intervalDomainLift])
  have hbdd : BddAbove
      (Set.range (fun x : intervalDomainPoint => |u τ x|)) := by
    have himg := isCompact_univ.image hc.abs
    rw [Set.image_univ] at himg
    exact himg.bddAbove
  change |intervalDomainLift (u τ) y| ≤ sSup _
  rw [intervalDomainLift, dif_pos hy]
  exact le_csSup hbdd ⟨⟨y, hy⟩, rfl⟩
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Mass bounded by supremum norm for a faithful `u^m` positive classical
slice. -/
theorem intervalDomainM_classicalSolution_mass_le_supNorm
    {p : CM2Params} {T t : ℝ} {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (ht : t ∈ Set.Ioo (0 : ℝ) T) :
    intervalDomainM.integral (u t) ≤ intervalDomainM.supNorm (u t) := by
  have hu_cont : ContinuousOn (intervalDomainLift (u t)) (Set.Icc (0 : ℝ) 1) :=
    Chemotaxis.Paper2.IntervalDomainM.solution_lift_continuousOn_Icc hsol ht
  have hu_int : IntervalIntegrable (intervalDomainLift (u t)) volume 0 1 := by
    apply ContinuousOn.intervalIntegrable
    simpa [Set.uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using hu_cont
  change intervalDomainIntegral (u t) ≤ intervalDomainSupNorm (u t)
  unfold intervalDomainIntegral
  calc ∫ y in (0:ℝ)..1, intervalDomainLift (u t) y
      ≤ ∫ _y in (0:ℝ)..1, intervalDomainSupNorm (u t) := by
        apply intervalIntegral.integral_mono_on (by norm_num) hu_int
          intervalIntegrable_const
        intro y hy
        exact le_trans (le_abs_self _) (abs_lift_le_supNorm_M hsol ht hy)
    _ = intervalDomainSupNorm (u t) := by simp
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Every bounded positive repulsive orbit is eventually below the carrying
capacity up to any margin. -/
theorem intervalDomainM_chiNonpos_eventually_supNorm_le_capacity_add
    (p : CM2Params) (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a) (hb : 0 < p.b)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in atTop,
      intervalDomainM.supNorm (u t) ≤
        (p.a / p.b) ^ (1 / p.α) + ε := by
  let c : ℝ := (p.a / p.b) ^ (1 / p.α)
  let K : ℝ := p.a - p.b * ((c + ε) ^ p.α)
  have hratio : 0 ≤ p.a / p.b := div_nonneg ha.le hb.le
  have hc_nonneg : 0 ≤ c := Real.rpow_nonneg hratio _
  have hcpow : c ^ p.α = p.a / p.b := by
    rw [show c = (p.a / p.b) ^ (1 / p.α) by rfl,
      ← Real.rpow_mul hratio, one_div_mul_cancel (ne_of_gt p.hα), Real.rpow_one]
  have hpow : c ^ p.α < (c + ε) ^ p.α :=
    Real.rpow_lt_rpow hc_nonneg (by linarith) p.hα
  have hdiv : p.a / p.b < (c + ε) ^ p.α := by rwa [hcpow] at hpow
  have hmul : p.a < p.b * ((c + ε) ^ p.α) := by
    simpa [mul_comm] using (div_lt_iff₀ hb).mp hdiv
  have hKneg : K < 0 := by dsimp [K]; linarith
  have hlin : Tendsto (fun t : ℝ => K * (t - 1)) atTop atBot := by
    have hbase : Tendsto (fun t : ℝ => K * t + (-K)) atTop atBot :=
      tendsto_atBot_add_const_right _ (-K)
        (tendsto_id.const_mul_atTop_of_neg hKneg)
    convert hbase using 1
    funext t; ring
  have hexp : Tendsto (fun t : ℝ => Real.exp (K * (t - 1)))
      atTop (𝓝 0) := Real.tendsto_exp_atBot.comp hlin
  have hdecay : Tendsto
      (fun t : ℝ => intervalDomainM.supNorm (u 1) *
        Real.exp (K * (t - 1))) atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds.mul hexp)
  have hthreshold : 0 < c + ε := by linarith
  have hevlt : ∀ᶠ t in atTop,
      intervalDomainM.supNorm (u 1) * Real.exp (K * (t - 1)) < c + ε :=
    (tendsto_order.1 hdecay).2 _ hthreshold
  filter_upwards [hevlt, eventually_ge_atTop (1 : ℝ)] with t hright ht
  by_contra hnot
  have habove : c + ε < intervalDomainM.supNorm (u t) := lt_of_not_ge hnot
  have hbound := intervalDomainM_chiNonpos_supNorm_decay_if_above_capacity_add
    p hχ ha hb huv hε ht (by simpa [c] using habove)
  have : intervalDomainM.supNorm (u t) ≤
      intervalDomainM.supNorm (u 1) * Real.exp (K * (t - 1)) := by
    simpa [K, c] using hbound
  linarith
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- The mass converges to the carrying capacity. -/
theorem intervalDomainM_chiNonpos_mass_tendsto_capacity
    (p : CM2Params) (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a) (hb : 0 < p.b)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    Tendsto (fun t => intervalDomainM.integral (u t)) atTop
      (𝓝 (positiveEquilibrium p ⟨ha, hb⟩).1) := by
  let c : ℝ := (positiveEquilibrium p ⟨ha, hb⟩).1
  have hc : 0 < c := positiveEquilibrium_fst_pos p ⟨ha, hb⟩
  change Tendsto (fun t => intervalDomainM.integral (u t)) atTop (𝓝 c)
  rw [Metric.tendsto_atTop]
  intro ε hε
  let d : ℝ := min (ε / 2) (c / 2)
  have hd : 0 < d := lt_min (by linarith) (by linarith)
  have hdc : d < c := lt_of_le_of_lt (min_le_right _ _) (by linarith)
  have hlower := intervalDomainM_chiNonpos_eventually_mass_ge_capacity_sub
    p hχ ha hb huv hd (by simpa [c] using hdc)
  have hmax := intervalDomainM_chiNonpos_eventually_supNorm_le_capacity_add
    p hχ ha hb huv (by linarith : 0 < ε / 2)
  apply eventually_atTop.1
  filter_upwards [hlower, hmax, eventually_ge_atTop (1 : ℝ)] with t hlow hsup ht
  have htPos : 0 < t := lt_of_lt_of_le zero_lt_one ht
  have hsol := huv.classical (t + 1) (by linarith)
  have hmassSup := intervalDomainM_classicalSolution_mass_le_supNorm hsol
    (⟨htPos, by linarith⟩ : t ∈ Set.Ioo (0 : ℝ) (t + 1))
  have hupper : intervalDomainM.integral (u t) ≤ c + ε / 2 :=
    hmassSup.trans (by simpa [c, positiveEquilibrium, one_div] using hsup)
  rw [Real.dist_eq, abs_lt]
  constructor <;> linarith [min_le_left (ε / 2) (c / 2)]
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
/-- Hölder-`1/2` static closeness: mass near capacity plus a supremum bound
force uniform closeness to the equilibrium. -/
theorem intervalDomainM_uniform_close_of_mass_and_upper_of_holder
    {c G ε : ℝ} (hc : 0 < c) (hG : 0 ≤ G) (hε : 0 < ε) :
    ∃ δ > 0, ∀ f : C(intervalDomainPoint, ℝ),
      (∀ x, 0 ≤ f x) →
      (∀ x, f x ≤ c + δ) →
      c - δ ≤ intervalDomain.integral f →
      (∀ x y, |f x - f y| ≤ G * |x.1 - y.1| ^ ((1 : ℝ) / 2)) →
      ∀ x, |f x - c| < ε := by
  have _ := hc
  let ell : ℝ := min (1 / 2 : ℝ) (((2 * ε) / (8 * (G + 1))) ^ 2)
  let L : ℝ := (2 * ε) * ell / 4
  have hG1 : 0 < G + 1 := by linarith
  have hell : 0 < ell := by
    dsimp [ell]; exact lt_min (by norm_num) (by positivity)
  have hL : 0 < L := by dsimp [L]; positivity
  let δ : ℝ := min (ε / 2) (L / 4)
  have hδ : 0 < δ := lt_min (by linarith) (by positivity)
  have hδε : δ ≤ ε / 2 := min_le_left _ _
  have hδL : δ ≤ L / 4 := min_le_right _ _
  refine ⟨δ, hδ, fun f _hf_nonneg hf_upper hmass hhol x => ?_⟩
  rw [abs_lt]
  refine ⟨?_, by linarith [hf_upper x]⟩
  by_contra hnot
  have hfx : f x ≤ c - ε := by linarith
  let deficit : C(intervalDomainPoint, ℝ) :=
    ⟨fun y => c + δ - f y, continuous_const.sub f.continuous⟩
  have hdef_nonneg_sub : ∀ y, 0 ≤ deficit y := fun y => by
    dsimp [deficit]; linarith [hf_upper y]
  have hdef_cont : ContinuousOn (intervalDomainLift deficit) (Set.Icc (0 : ℝ) 1) :=
    Chemotaxis.Paper2.IntervalDomainM.lift_continuousOn_Icc_of_continuous deficit.continuous
  have hdef_nonneg : ∀ y, 0 ≤ intervalDomainLift deficit y := by
    intro y
    by_cases hy : y ∈ Set.Icc (0 : ℝ) 1
    · rw [intervalDomainLift, dif_pos hy]; exact hdef_nonneg_sub _
    · simp [intervalDomainLift, hy]
  have hdef_hol : ∀ y ∈ Set.Icc (0 : ℝ) 1, ∀ z ∈ Set.Icc (0 : ℝ) 1,
      |intervalDomainLift deficit y - intervalDomainLift deficit z| ≤
        G * |y - z| ^ ((1 : ℝ) / 2) := by
    intro y hy z hz
    have hd := hhol ⟨y, hy⟩ ⟨z, hz⟩
    have hval : |intervalDomainLift deficit y - intervalDomainLift deficit z|
        = |f ⟨y, hy⟩ - f ⟨z, hz⟩| := by
      simp only [intervalDomainLift, hy, hz, dif_pos, deficit, ContinuousMap.coe_mk]
      rw [abs_sub_comm]
      congr 1; ring
    rw [hval]
    simpa using hd
  have hdef_at_x : ε ≤ intervalDomainLift deficit x.1 := by
    have : intervalDomainLift deficit x.1 = c + δ - f x := by
      simp [deficit, intervalDomainLift]
    rw [this]; linarith
  have hbdd : BddAbove (intervalDomainLift deficit '' Set.Icc (0 : ℝ) 1) :=
    (isCompact_Icc.image_of_continuousOn hdef_cont).bddAbove
  have hsup : (2 * ε) / 2 ≤
      sSup (intervalDomainLift deficit '' Set.Icc (0 : ℝ) 1) :=
    (by linarith : (2 * ε) / 2 ≤ intervalDomainLift deficit x.1).trans
      (le_csSup hbdd ⟨x.1, x.2, rfl⟩)
  have hgeom := interval_holder_mass_lower_of_sSup_ge_half
    (c := 2 * ε) (G := G) (by positivity) hG hdef_cont hdef_nonneg hdef_hol hsup
  have hgeom' : L ≤ intervalDomain.integral deficit := by
    simpa [L, ell, intervalDomain, intervalDomainIntegral] using hgeom
  have hdefIntegral : intervalDomain.integral deficit =
      c + δ - intervalDomain.integral f := by
    exact intervalDomain_integral_const_sub (c + δ) f
  have hdefUpper : intervalDomain.integral deficit ≤ 2 * δ := by
    rw [hdefIntegral]; linarith
  linarith
end
end Chemotaxis.Paper3
end

open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Filter Set Topology MeasureTheory
open Chemotaxis.IntervalDomain
open Chemotaxis.Paper2 hiding BoundedDomainData Lemma_3_1
open Chemotaxis.MinPersistenceAtoms
open Chemotaxis
open Chemotaxis.Paper3
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint

theorem solution
    (p : CM2Params) (hχ : p.χ₀ ≤ 0) (ha : 0 < p.a) (hb : 0 < p.b)
    {u v : ℝ → intervalDomainPoint → ℝ}
    (huv : PositiveGlobalBoundedSolution intervalDomainM p u v) :
    UniformConvergesInSup intervalDomainM u (positiveEquilibrium p ⟨ha, hb⟩).1 := by
  let c : ℝ := (positiveEquilibrium p ⟨ha, hb⟩).1
  have hc : 0 < c := positiveEquilibrium_fst_pos p ⟨ha, hb⟩
  obtain ⟨Thol, Mhol, G, hThol, _hMhol, hG, _hsupHol, hhol⟩ :=
    intervalDomainM_globalBounded_eventual_holder p huv
  have hmasslim := intervalDomainM_chiNonpos_mass_tendsto_capacity p hχ ha hb huv
  unfold UniformConvergesInSup
  change Tendsto (fun t => intervalDomainM.supNorm (fun x => u t x - c)) atTop (𝓝 0)
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨δ, hδ, hstatic⟩ :=
    intervalDomainM_uniform_close_of_mass_and_upper_of_holder
      hc hG (by linarith : 0 < ε / 2)
  let δ₀ : ℝ := min δ (c / 2)
  have hδ₀ : 0 < δ₀ := lt_min hδ (by linarith)
  have hδ₀δ : δ₀ ≤ δ := min_le_left _ _
  have hmax := intervalDomainM_chiNonpos_eventually_supNorm_le_capacity_add
    p hχ ha hb huv hδ₀
  have hmassClose : ∀ᶠ t in atTop,
      dist (intervalDomainM.integral (u t)) c < δ₀ := by
    have hball := hmasslim.eventually (Metric.ball_mem_nhds c hδ₀)
    simpa [Metric.mem_ball, c] using hball
  apply eventually_atTop.1
  filter_upwards [hmax, hmassClose,
    eventually_ge_atTop (max Thol (1 : ℝ))] with t hmax_t hmass_t ht
  have htPos : 0 < t := lt_of_lt_of_le zero_lt_one ((le_max_right Thol (1 : ℝ)).trans ht)
  have hsol := huv.classical (t + 1) (by linarith)
  have htMem : t ∈ Set.Ioo (0 : ℝ) (t + 1) := ⟨htPos, by linarith⟩
  let ft : C(intervalDomainPoint, ℝ) :=
    ⟨u t, Chemotaxis.Paper2.IntervalDomainM.solutionSlice_continuous hsol htMem⟩
  have hft_nonneg : ∀ x, 0 ≤ ft x := fun _x => (hsol.u_pos_prime htMem.1 htMem.2).le
  have hft_upper : ∀ x, ft x ≤ c + δ := by
    intro x
    have hpoint : ft x ≤ intervalDomainM.supNorm (u t) :=
      le_trans (le_abs_self (ft x))
        (by
          have := abs_lift_le_supNorm_M hsol htMem x.2
          have hsimpa := this;
          simp only [intervalDomainLift, Subtype.coe_prop, ↓reduceDIte, ContinuousMap.coe_mk,
                     ge_iff_le, ft] at hsimpa ⊢; exact hsimpa)
    have hsupδ₀ : intervalDomainM.supNorm (u t) ≤ c + δ₀ := by
      simpa [c, positiveEquilibrium, one_div] using hmax_t
    linarith
  have hft_mass : c - δ ≤ intervalDomain.integral ft := by
    rw [Real.dist_eq, abs_lt] at hmass_t
    have : c - δ ≤ intervalDomainM.integral (u t) := by linarith
    exact this
  have hft_hol : ∀ x y, |ft x - ft y| ≤ G * |x.1 - y.1| ^ ((1 : ℝ) / 2) :=
    fun x y => hhol t ((le_max_left Thol (1 : ℝ)).trans ht) x y
  have hpointClose : ∀ x, |ft x - c| < ε / 2 :=
    hstatic ft hft_nonneg hft_upper hft_mass hft_hol
  have hsup_le : intervalDomainM.supNorm (fun x => u t x - c) ≤ ε / 2 :=
    intervalDomain_supNorm_le_of_pointwise_abs_le (fun x => (hpointClose x).le)
  have hsup_nonneg : 0 ≤ intervalDomainM.supNorm (fun x => u t x - c) :=
    intervalDomain_supNorm_nonneg_of_pointwise_abs_bounded (fun x => (hpointClose x).le)
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsup_nonneg]
  linarith
