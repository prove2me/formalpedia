-- Prove2me | solution 1 for Chemotaxis.Paper2.IntervalDomainM.intervalDomainM_classical_initial_u_unique_on_short
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-16T00:15:59.507949+00:00
-- url     : https://prove2.me/submissions/5a4f4e71-6edb-4dd0-91d7-883397e69236

import Definitions.hex_a8.hex_53.Def_Chemotaxis_PDE_Interval_IntervalDomainContinuousExtension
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
import Theorems.hex_6d.hex_13.Thm_Chemotaxis_Paper2_IntervalDomainM_intervalDomainM_classical_restart_diff_bound

set_option maxSynthPendingDepth 3

section
open Chemotaxis.Paper2
open Filter Topology
namespace Chemotaxis.Paper2
noncomputable section
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
lemma PaperPositiveInitialDatum.admissible
    {D : _root_.Chemotaxis.Paper2.BoundedDomainData} {u₀ : D.Point → ℝ}
    (h : PaperPositiveInitialDatum D u₀) :
    D.initialAdmissible u₀ :=
  h.1
end
end Chemotaxis.Paper2
end

section
open Chemotaxis.Paper2
open Chemotaxis.IntervalDomain MeasureTheory Set
open scoped Topology
namespace Chemotaxis.Paper2.IntervalDomainM
noncomputable section
open Chemotaxis.Paper2.IntervalDomainEnergyStep
attribute [-instance] Chemotaxis.IntervalDomain.instTopologicalSpaceIntervalDomainPoint_1 Chemotaxis.IntervalDuhamelIntegrability.instTopologicalSpaceIntervalDomainPoint in
theorem bddAbove_range_abs_diff_of_bddAbove
    {f g : intervalDomain.Point → ℝ}
    (hf : BddAbove (Set.range (fun x => |f x|)))
    (hg : BddAbove (Set.range (fun x => |g x|))) :
    BddAbove (Set.range (fun x => |f x - g x|)) := by
  obtain ⟨Mf, hMf⟩ := hf
  obtain ⟨Mg, hMg⟩ := hg
  refine ⟨Mf + Mg, ?_⟩
  rintro _ ⟨x, rfl⟩
  exact (abs_sub (f x) (g x)).trans
    (add_le_add (hMf ⟨x, rfl⟩) (hMg ⟨x, rfl⟩))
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
/-- The concrete initial sup-norm trace controls every point of a faithful
general-`m` classical slice. -/
theorem intervalDomainM_initialTrace_pointwise_abs_lt_of_classical
    {p : CM2Params} {T : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u v : ℝ → intervalDomainPoint → ℝ}
    (hsol : IsPaper2ClassicalSolution intervalDomainM p T u v)
    (htrace : InitialTrace intervalDomainM u₀ u)
    (hu₀b : BddAbove (Set.range (fun x : intervalDomainPoint => |u₀ x|)))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ t, 0 < t → t < δ →
      ∀ x : intervalDomainPoint, |u t x - u₀ x| < ε := by
  obtain ⟨δtrace, hδtrace, hsmall⟩ := htrace.eventually_small hε
  refine ⟨min δtrace T, lt_min hδtrace hsol.T_pos, ?_⟩
  intro t ht htδ x
  have httrace : t < δtrace := htδ.trans_le (min_le_left _ _)
  have htT : t < T := htδ.trans_le (min_le_right _ _)
  have hbdd := bddAbove_range_abs_diff_of_bddAbove
    (solution_slice_abs_bddAbove hsol ⟨ht, htT⟩) hu₀b
  have hsup : intervalDomainSupNorm (fun y => u t y - u₀ y) < ε := by
    simpa [intervalDomainM] using hsmall t ht httrace
  exact (le_csSup hbdd ⟨x, rfl⟩).trans_lt hsup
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
    {p : CM2Params} {T₁ T₂ : ℝ}
    {u₀ : intervalDomainPoint → ℝ}
    {u₁ v₁ u₂ v₂ : ℝ → intervalDomainPoint → ℝ}
    (hu₀ : PaperPositiveInitialDatum intervalDomainM u₀)
    (hsol₁ : IsPaper2ClassicalSolution intervalDomainM p T₁ u₁ v₁)
    (hsol₂ : IsPaper2ClassicalSolution intervalDomainM p T₂ u₂ v₂)
    (htr₁ : InitialTrace intervalDomainM u₀ u₁)
    (htr₂ : InitialTrace intervalDomainM u₀ u₂) :
    ∃ H > 0, ∀ t, 0 < t → t < H →
      ∀ x : intervalDomainPoint, u₁ t x = u₂ t x := by
  have hu₀adm :
      BddAbove (Set.range (fun x : intervalDomainPoint => |u₀ x|)) ∧
        Continuous u₀ := by
    simpa [intervalDomainM] using hu₀.admissible
  obtain ⟨η, hη, hηle⟩ := hu₀.floor
  obtain ⟨B, hB⟩ := hu₀adm.1
  let x₀ : intervalDomainPoint := ⟨0, by constructor <;> norm_num⟩
  have hB_nn : 0 ≤ B := (abs_nonneg (u₀ x₀)).trans (hB ⟨x₀, rfl⟩)
  set c : ℝ := η / 2 with hcdef
  have hc : 0 < c := by rw [hcdef]; linarith
  set M : ℝ := B + 1 with hMdef
  have hM : 0 < M := by rw [hMdef]; linarith
  have hcM : c ≤ M := by
    have hηB : η ≤ B :=
      (hηle x₀).trans ((le_abs_self (u₀ x₀)).trans (hB ⟨x₀, rfl⟩))
    rw [hcdef, hMdef]
    linarith
  set ε₀ : ℝ := min c 1 with hε₀def
  have hε₀ : 0 < ε₀ := lt_min hc one_pos
  obtain ⟨δ₁, hδ₁, hclose₁⟩ :=
    intervalDomainM_initialTrace_pointwise_abs_lt_of_classical
      hsol₁ htr₁ hu₀adm.1 hε₀
  obtain ⟨δ₂, hδ₂, hclose₂⟩ :=
    intervalDomainM_initialTrace_pointwise_abs_lt_of_classical
      hsol₂ htr₂ hu₀adm.1 hε₀
  obtain ⟨CL, hCL, hCL_lip⟩ :=
    Chemotaxis.IntervalDomainExistence.intervalLogisticSource_lipschitz p hM
  set CQ : ℝ := chemFluxMLipschitzConstant p c M with hCQdef
  have hCQ : 0 ≤ CQ := chemFluxMLipschitzConstant_nonneg p hc hcM
  set A : ℝ := |p.χ₀| *
      (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
        2 * CQ) with hAdef
  have hA : 0 ≤ A := by
    rw [hAdef]
    exact mul_nonneg (abs_nonneg _)
      (mul_nonneg
        (mul_nonneg heatGradientLinftyLinftyConstant_nonneg
          (by norm_num)) hCQ)
  obtain ⟨H₀, hH₀, hsmall₀⟩ :=
    exists_small_contraction_time_target hA hCL.le one_pos
  set R : ℝ := min H₀ (min δ₁ (min δ₂ (min T₁ T₂))) with hRdef
  have hR : 0 < R := lt_min hH₀ (lt_min hδ₁ (lt_min hδ₂
    (lt_min hsol₁.T_pos hsol₂.T_pos)))
  set H : ℝ := R / 3 with hHdef
  have hH : 0 < H := by rw [hHdef]; linarith
  have h2H_R : 2 * H < R := by rw [hHdef]; linarith
  have hH_H₀ : H ≤ H₀ := by
    rw [hHdef]
    exact (div_le_self hR.le (by norm_num)).trans (min_le_left _ _)
  have hcontract :
      |p.χ₀| *
          (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
            (2 * Real.sqrt H) * chemFluxMLipschitzConstant p c M) +
        H * CL < 1 := by
    have hsqrt : Real.sqrt H ≤ Real.sqrt H₀ :=
      Real.sqrt_le_sqrt hH_H₀
    have hAstep : A * Real.sqrt H ≤ A * Real.sqrt H₀ :=
      mul_le_mul_of_nonneg_left hsqrt hA
    have hCLstep : CL * H ≤ CL * H₀ :=
      mul_le_mul_of_nonneg_left hH_H₀ hCL.le
    have hmono : A * Real.sqrt H + CL * H ≤
        A * Real.sqrt H₀ + CL * H₀ := add_le_add hAstep hCLstep
    rw [hAdef, hCQdef] at hmono
    calc
      _ = |p.χ₀| *
            (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
              2 * chemFluxMLipschitzConstant p c M) * Real.sqrt H +
          CL * H := by ring
      _ ≤ |p.χ₀| *
            (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
              2 * chemFluxMLipschitzConstant p c M) * Real.sqrt H₀ +
          CL * H₀ := hmono
      _ < 1 := hsmall₀
  refine ⟨H, hH, ?_⟩
  intro t ht htH x
  have hq_lt := hcontract
  set q : ℝ :=
    |p.χ₀| *
        (Chemotaxis.HeatKernelGradientEstimates.heatGradientLinftyLinftyConstant *
          (2 * Real.sqrt H) * chemFluxMLipschitzConstant p c M) +
      H * CL with hqdef
  have hq_lt' : q < 1 := by simpa [q] using hq_lt
  have hq_nn : 0 ≤ q := by
    rw [hqdef]
    exact add_nonneg
      (mul_nonneg (abs_nonneg _)
        (mul_nonneg
          (mul_nonneg heatGradientLinftyLinftyConstant_nonneg
            (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))) hCQ))
      (mul_nonneg hH.le hCL.le)
  by_contra hne
  have hdiff_pos : 0 < |u₁ t x - u₂ t x| :=
    abs_pos.mpr (sub_ne_zero.mpr hne)
  set e : ℝ := (1 - q) * |u₁ t x - u₂ t x| / 2 with hedef
  have he : 0 < e := by
    rw [hedef]
    exact div_pos (mul_pos (sub_pos.mpr hq_lt') hdiff_pos) (by norm_num)
  obtain ⟨δe₁, hδe₁, htracee₁⟩ :=
    intervalDomainM_initialTrace_pointwise_abs_lt_of_classical
      hsol₁ htr₁ hu₀adm.1 (show 0 < e / 2 by positivity)
  obtain ⟨δe₂, hδe₂, htracee₂⟩ :=
    intervalDomainM_initialTrace_pointwise_abs_lt_of_classical
      hsol₂ htr₂ hu₀adm.1 (show 0 < e / 2 by positivity)
  set a : ℝ := min (t / 2) (min (δe₁ / 2) (δe₂ / 2)) with hadef
  have ha : 0 < a := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hat : a < t := by
    have := min_le_left (t / 2) (min (δe₁ / 2) (δe₂ / 2))
    rw [← hadef] at this
    linarith
  have haδe₁ : a < δe₁ := by
    have := (min_le_right (t / 2) (min (δe₁ / 2) (δe₂ / 2))).trans
      (min_le_left (δe₁ / 2) (δe₂ / 2))
    rw [← hadef] at this
    linarith
  have haδe₂ : a < δe₂ := by
    have := (min_le_right (t / 2) (min (δe₁ / 2) (δe₂ / 2))).trans
      (min_le_right (δe₁ / 2) (δe₂ / 2))
    rw [← hadef] at this
    linarith
  have haH : a < H := hat.trans htH
  have haH_R : a + H < R := by linarith
  have haHT₁ : a + H < T₁ :=
    haH_R.trans_le ((min_le_right H₀ (min δ₁ (min δ₂ (min T₁ T₂)))).trans
      ((min_le_right δ₁ (min δ₂ (min T₁ T₂))).trans
        ((min_le_right δ₂ (min T₁ T₂)).trans (min_le_left _ _))))
  have haHT₂ : a + H < T₂ :=
    haH_R.trans_le ((min_le_right H₀ (min δ₁ (min δ₂ (min T₁ T₂)))).trans
      ((min_le_right δ₁ (min δ₂ (min T₁ T₂))).trans
        ((min_le_right δ₂ (min T₁ T₂)).trans (min_le_right _ _))))
  have htime_bounds : ∀ s, 0 < s → s ≤ H →
      0 < a + s ∧ a + s < δ₁ ∧ a + s < δ₂ := by
    intro s hs hsH
    have hasR : a + s < R := by linarith
    have hRδ₁ : R ≤ δ₁ :=
      (min_le_right H₀ (min δ₁ (min δ₂ (min T₁ T₂)))).trans
        (min_le_left _ _)
    have hRδ₂ : R ≤ δ₂ :=
      (min_le_right H₀ (min δ₁ (min δ₂ (min T₁ T₂)))).trans
        ((min_le_right δ₁ (min δ₂ (min T₁ T₂))).trans (min_le_left _ _))
    exact ⟨by linarith, hasR.trans_le hRδ₁, hasR.trans_le hRδ₂⟩
  have hub₁ : ∀ s, 0 < s → s ≤ H → ∀ y,
      |classicalRestartTrajectoryM a H u₁ s y| ≤ M := by
    intro s hs hsH y
    have hb := htime_bounds s hs hsH
    have hclose := hclose₁ (a + s) hb.1 hb.2.1 y
    have hu₀B : |u₀ y| ≤ B := hB ⟨y, rfl⟩
    rw [classicalRestartTrajectoryM_eq ⟨hs.le, hsH⟩]
    calc
      |u₁ (a + s) y| =
          |(u₁ (a + s) y - u₀ y) + u₀ y| := by congr 1; ring
      _ ≤ |u₁ (a + s) y - u₀ y| + |u₀ y| := abs_add_le _ _
      _ = |u₀ y| + |u₁ (a + s) y - u₀ y| := add_comm _ _
      _ ≤ B + 1 := add_le_add hu₀B ((hclose.le.trans (min_le_right _ _)))
      _ = M := hMdef.symm
  have hub₂ : ∀ s, 0 < s → s ≤ H → ∀ y,
      |classicalRestartTrajectoryM a H u₂ s y| ≤ M := by
    intro s hs hsH y
    have hb := htime_bounds s hs hsH
    have hclose := hclose₂ (a + s) hb.1 hb.2.2 y
    have hu₀B : |u₀ y| ≤ B := hB ⟨y, rfl⟩
    rw [classicalRestartTrajectoryM_eq ⟨hs.le, hsH⟩]
    calc
      |u₂ (a + s) y| =
          |(u₂ (a + s) y - u₀ y) + u₀ y| := by congr 1; ring
      _ ≤ |u₂ (a + s) y - u₀ y| + |u₀ y| := abs_add_le _ _
      _ = |u₀ y| + |u₂ (a + s) y - u₀ y| := add_comm _ _
      _ ≤ B + 1 := add_le_add hu₀B ((hclose.le.trans (min_le_right _ _)))
      _ = M := hMdef.symm
  have huf₁ : ∀ s, 0 < s → s ≤ H → ∀ y,
      c ≤ classicalRestartTrajectoryM a H u₁ s y := by
    intro s hs hsH y
    have hb := htime_bounds s hs hsH
    have hclose := hclose₁ (a + s) hb.1 hb.2.1 y
    rw [classicalRestartTrajectoryM_eq ⟨hs.le, hsH⟩]
    have hfloor := hηle y
    have habs_lower := neg_le_of_abs_le hclose.le
    rw [hε₀def] at habs_lower
    have heps : ε₀ ≤ c := min_le_left _ _
    linarith
  have huf₂ : ∀ s, 0 < s → s ≤ H → ∀ y,
      c ≤ classicalRestartTrajectoryM a H u₂ s y := by
    intro s hs hsH y
    have hb := htime_bounds s hs hsH
    have hclose := hclose₂ (a + s) hb.1 hb.2.2 y
    rw [classicalRestartTrajectoryM_eq ⟨hs.le, hsH⟩]
    have hfloor := hηle y
    have habs_lower := neg_le_of_abs_le hclose.le
    rw [hε₀def] at habs_lower
    have heps : ε₀ ≤ c := min_le_left _ _
    linarith
  have hdatum : ∀ y, |u₁ a y - u₂ a y| ≤ e := by
    intro y
    have h1 := htracee₁ a ha haδe₁ y
    have h2 := htracee₂ a ha haδe₂ y
    calc
      |u₁ a y - u₂ a y| =
          |(u₁ a y - u₀ y) + (u₀ y - u₂ a y)| := by congr 1; ring
      _ ≤ |u₁ a y - u₀ y| + |u₀ y - u₂ a y| := abs_add_le _ _
      _ = |u₁ a y - u₀ y| + |u₂ a y - u₀ y| := by
        rw [abs_sub_comm (u₀ y) (u₂ a y)]
      _ ≤ e := by linarith
  have hdiff := intervalDomainM_classical_restart_diff_bound
    hsol₁ hsol₂ ha hH haHT₁ haHT₂ hc hcM hCL.le hCL_lip
      hub₁ huf₁ hub₂ huf₂ he.le hdatum hcontract
      (t - a) (sub_nonneg.mpr hat.le) (by linarith) x
  have hediv : e / (1 - q) = |u₁ t x - u₂ t x| / 2 := by
    rw [hedef]
    field_simp [ne_of_gt (sub_pos.mpr hq_lt')]
  rw [show a + (t - a) = t by ring, ← hqdef, hediv] at hdiff
  linarith
