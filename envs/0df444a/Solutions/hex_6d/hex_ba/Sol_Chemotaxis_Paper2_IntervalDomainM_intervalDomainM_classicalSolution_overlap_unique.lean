-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainM.intervalDomainM_classicalSolution_overlap_unique
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:16:22.433111+00:00
-- url     : https://prove2.me/submissions/31b20c89-b6e0-43d4-98f3-a9fb6b9ffda1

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
import Theorems.hex_a4.hex_ef.Thm_Chemotaxis_Paper2_IntervalDomainM_intervalDomainM_classical_initial_u_unique_on_short
import Theorems.hex_ad.hex_a2.Thm_Chemotaxis_Paper2_IntervalDomainM_intervalDomainM_classical_restart_unique_of_eq_at
import Theorems.hex_3e.hex_17.Thm_Chemotaxis_Paper2_IntervalDomainM_solution_v_rawCoeff_ellipticM

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
theorem classicalRestartTrajectoryM_eq
    {a h r : ℝ} {u : ℝ → intervalDomainPoint → ℝ}
    (hr : r ∈ Icc (0 : ℝ) h) :
    classicalRestartTrajectoryM a h u r = u (a + r) := by
  funext x
  simp [classicalRestartTrajectoryM, restartTimeClamp_eq_self hr]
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint in
/-- On a positive slice the chemical component is determined uniquely by the
cell-density component through the Neumann elliptic resolver. -/
theorem intervalDomainM_solution_v_eq_of_u_eq
    {p : CM2Params} {T₁ T₂ t : ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → intervalDomainPoint → ℝ}
    (hsol₁ : IsPaper2ClassicalSolution intervalDomainM p T₁ u₁ v₁)
    (hsol₂ : IsPaper2ClassicalSolution intervalDomainM p T₂ u₂ v₂)
    (ht₁ : t ∈ Ioo (0 : ℝ) T₁) (ht₂ : t ∈ Ioo (0 : ℝ) T₂)
    (hu : u₁ t = u₂ t) : v₁ t = v₂ t := by
  have hv₁cont : ContinuousOn (intervalDomainLift (v₁ t)) (Icc (0 : ℝ) 1) :=
    (hsol₁.regularity.2.2.2.2.1 t ht₁).2.1.continuousOn
  have hv₂cont : ContinuousOn (intervalDomainLift (v₂ t)) (Icc (0 : ℝ) 1) :=
    (hsol₂.regularity.2.2.2.2.1 t ht₂).2.1.continuousOn
  have hinterior : Set.EqOn (intervalDomainLift (v₁ t))
      (intervalDomainLift (v₂ t)) (Ioo (0 : ℝ) 1) := by
    intro y hy
    rw [← solution_v_eq_resolver_pointwiseM hsol₁ ht₁ hy,
      ← solution_v_eq_resolver_pointwiseM hsol₂ ht₂ hy, hu]
  have hclosed : Set.EqOn (intervalDomainLift (v₁ t))
      (intervalDomainLift (v₂ t)) (Icc (0 : ℝ) 1) := by
    refine hinterior.of_subset_closure hv₁cont hv₂cont Ioo_subset_Icc_self ?_
    rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
  funext x
  simpa [intervalDomainLift, x.2] using hclosed x.2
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
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint

theorem solution
    {p : CM2Params} {T₁ T₂ : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → intervalDomainPoint → ℝ}
    (hu₀ : PaperPositiveInitialDatum intervalDomainM u₀)
    (hsol₁ : IsPaper2ClassicalSolution intervalDomainM p T₁ u₁ v₁)
    (hsol₂ : IsPaper2ClassicalSolution intervalDomainM p T₂ u₂ v₂)
    (htr₁ : InitialTrace intervalDomainM u₀ u₁)
    (htr₂ : InitialTrace intervalDomainM u₀ u₂) :
    ∀ t, 0 < t → t < min T₁ T₂ →
      ∀ x : intervalDomainPoint, u₁ t x = u₂ t x ∧ v₁ t x = v₂ t x := by
  obtain ⟨Hinit, hHinit, hinit⟩ :=
    intervalDomainM_classical_initial_u_unique_on_short
      hu₀ hsol₁ hsol₂ htr₁ htr₂
  intro t ht htT x
  set a : ℝ := min (Hinit / 2) (t / 2) with hadef
  have ha : 0 < a := lt_min (by linarith) (by linarith)
  have haH : a < Hinit := by
    have := min_le_left (Hinit / 2) (t / 2)
    rw [← hadef] at this
    linarith
  have hat : a < t := by
    have := min_le_right (Hinit / 2) (t / 2)
    rw [← hadef] at this
    linarith
  have heq_a : u₁ a = u₂ a := by
    funext y
    exact hinit a ha haH y
  have htT₁ : t < T₁ := htT.trans_le (min_le_left _ _)
  have htT₂ : t < T₂ := htT.trans_le (min_le_right _ _)
  obtain ⟨c₁, M₁, hc₁, hcM₁, hb₁⟩ :=
    intervalDomainM_u_two_sided_on_compact hsol₁ ha hat.le htT₁
  obtain ⟨c₂, M₂, hc₂, hcM₂, hb₂⟩ :=
    intervalDomainM_u_two_sided_on_compact hsol₂ ha hat.le htT₂
  set c : ℝ := min c₁ c₂ with hcdef
  set M : ℝ := max M₁ M₂ with hMdef
  have hc : 0 < c := by rw [hcdef]; exact lt_min hc₁ hc₂
  have hcM : c ≤ M := by
    rw [hcdef, hMdef]
    exact (min_le_left _ _).trans (hcM₁.trans (le_max_left _ _))
  obtain ⟨CL, hCL, hCL_lip⟩ :=
    Chemotaxis.IntervalDomainExistence.intervalLogisticSource_lipschitz p
      (hc.trans_le hcM)
  set CQ : ℝ := chemFluxMLipschitzConstant p c M with hCQdef
  have hCQ : 0 ≤ CQ := chemFluxMLipschitzConstant_nonneg p hc hcM
  set A : ℝ := |p.χ₀| *
      (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
        2 * CQ) with hAdef
  have hA : 0 ≤ A := by
    rw [hAdef]
    exact mul_nonneg (abs_nonneg _)
      (mul_nonneg
        (mul_nonneg heatGradientLinftyLinftyConstant_nonneg (by norm_num)) hCQ)
  obtain ⟨h₀, hh₀, hsmall⟩ :=
    exists_small_contraction_time_target hA hCL.le one_pos
  obtain ⟨n, hn⟩ := exists_nat_gt ((t - a) / h₀)
  have hratio : 0 < (t - a) / h₀ := div_pos (sub_pos.mpr hat) hh₀
  have hnreal : 0 < (n : ℝ) := hratio.trans hn
  have hnpos : 0 < n := by exact_mod_cast hnreal
  set hstep : ℝ := (t - a) / (n : ℝ) with hstepdef
  have hhstep : 0 < hstep := by
    rw [hstepdef]
    exact div_pos (sub_pos.mpr hat) hnreal
  have hstep_lt : hstep < h₀ := by
    have hmul : t - a < (n : ℝ) * h₀ := (div_lt_iff₀ hh₀).mp hn
    rw [hstepdef]
    exact (div_lt_iff₀ hnreal).2 (by simpa [mul_comm] using hmul)
  have hstep_contract :
      |p.χ₀| *
          (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
            (2 * Real.sqrt hstep) * chemFluxMLipschitzConstant p c M) +
        hstep * CL < 1 := by
    have hsqrt : Real.sqrt hstep ≤ Real.sqrt h₀ :=
      Real.sqrt_le_sqrt hstep_lt.le
    have hAstep : A * Real.sqrt hstep ≤ A * Real.sqrt h₀ :=
      mul_le_mul_of_nonneg_left hsqrt hA
    have hCLstep : CL * hstep ≤ CL * h₀ :=
      mul_le_mul_of_nonneg_left hstep_lt.le hCL.le
    have hmono := add_le_add hAstep hCLstep
    rw [hAdef, hCQdef] at hmono
    calc
      _ = |p.χ₀| *
            (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
              2 * chemFluxMLipschitzConstant p c M) * Real.sqrt hstep +
          CL * hstep := by ring
      _ ≤ |p.χ₀| *
            (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
              2 * chemFluxMLipschitzConstant p c M) * Real.sqrt h₀ +
          CL * h₀ := hmono
      _ < 1 := hsmall
  have hend : a + (n : ℝ) * hstep = t := by
    rw [hstepdef]
    field_simp [ne_of_gt hnreal]
    ring
  have hgrid : ∀ k : ℕ, k ≤ n →
      u₁ (a + (k : ℝ) * hstep) = u₂ (a + (k : ℝ) * hstep) := by
    intro k
    induction k with
    | zero =>
        intro _
        simpa using heq_a
    | succ k ih =>
        intro hkn
        have hklt : k < n := Nat.lt_of_succ_le hkn
        have hkle : k ≤ n := hklt.le
        have heqk := ih hkle
        set ak : ℝ := a + (k : ℝ) * hstep with hakdef
        have hak : 0 < ak := by
          rw [hakdef]
          exact add_pos_of_pos_of_nonneg ha
            (mul_nonneg (Nat.cast_nonneg _) hhstep.le)
        have hendk : ak + hstep = a + ((k + 1 : ℕ) : ℝ) * hstep := by
          rw [hakdef, Nat.cast_add, Nat.cast_one]
          ring
        have hkend_le : a + ((k + 1 : ℕ) : ℝ) * hstep ≤ t := by
          rw [← hend]
          gcongr
        have hakT₁ : ak + hstep < T₁ := by rw [hendk]; exact hkend_le.trans_lt htT₁
        have hakT₂ : ak + hstep < T₂ := by rw [hendk]; exact hkend_le.trans_lt htT₂
        have htraj₁ : ∀ s, 0 < s → s ≤ hstep → ∀ y,
            c ≤ classicalRestartTrajectoryM ak hstep u₁ s y ∧
              |classicalRestartTrajectoryM ak hstep u₁ s y| ≤ M := by
          intro s hs hsh y
          have htime_lo : a ≤ ak + s := by
            rw [hakdef]
            have hkterm : 0 ≤ (k : ℝ) * hstep :=
              mul_nonneg (Nat.cast_nonneg _) hhstep.le
            linarith
          have htime_hi : ak + s ≤ t := by
            calc
              ak + s ≤ ak + hstep := by linarith
              _ = a + ((k + 1 : ℕ) : ℝ) * hstep := hendk
              _ ≤ t := hkend_le
          have hb := hb₁ (ak + s) ⟨htime_lo, htime_hi⟩ y
          rw [classicalRestartTrajectoryM_eq ⟨hs.le, hsh⟩]
          exact ⟨(min_le_left _ _).trans hb.1,
            hb.2.trans (by rw [hMdef]; exact le_max_left _ _)⟩
        have htraj₂ : ∀ s, 0 < s → s ≤ hstep → ∀ y,
            c ≤ classicalRestartTrajectoryM ak hstep u₂ s y ∧
              |classicalRestartTrajectoryM ak hstep u₂ s y| ≤ M := by
          intro s hs hsh y
          have htime_lo : a ≤ ak + s := by
            rw [hakdef]
            have hkterm : 0 ≤ (k : ℝ) * hstep :=
              mul_nonneg (Nat.cast_nonneg _) hhstep.le
            linarith
          have htime_hi : ak + s ≤ t := by
            calc
              ak + s ≤ ak + hstep := by linarith
              _ = a + ((k + 1 : ℕ) : ℝ) * hstep := hendk
              _ ≤ t := hkend_le
          have hb := hb₂ (ak + s) ⟨htime_lo, htime_hi⟩ y
          rw [classicalRestartTrajectoryM_eq ⟨hs.le, hsh⟩]
          exact ⟨(min_le_right _ _).trans hb.1,
            hb.2.trans (by rw [hMdef]; exact le_max_right _ _)⟩
        have hnext := intervalDomainM_classical_restart_unique_of_eq_at
          hsol₁ hsol₂ hak hhstep hakT₁ hakT₂ hc hcM hCL.le hCL_lip
          (fun s hs hsh y => (htraj₁ s hs hsh y).2)
          (fun s hs hsh y => (htraj₁ s hs hsh y).1)
          (fun s hs hsh y => (htraj₂ s hs hsh y).2)
          (fun s hs hsh y => (htraj₂ s hs hsh y).1)
          hstep_contract (by simpa [ak, hakdef] using heqk)
          hstep hhstep.le le_rfl
        rw [hendk] at hnext
        funext y
        exact hnext y
  have hu : u₁ t = u₂ t := by
    rw [← hend]
    exact hgrid n le_rfl
  have hv : v₁ t = v₂ t :=
    intervalDomainM_solution_v_eq_of_u_eq hsol₁ hsol₂
      ⟨ht, htT₁⟩ ⟨ht, htT₂⟩ hu
  exact ⟨congrFun hu x, congrFun hv x⟩
